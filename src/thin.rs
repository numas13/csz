use core::{
    cmp::Ordering,
    ffi::{c_char, CStr},
    fmt::{self, Write},
    hash::{Hash, Hasher},
    marker::PhantomData,
    ptr::{self, NonNull},
    slice,
};

#[cfg(feature = "alloc")]
use alloc::ffi::CString;

use crate::{ffi, macros::const_assert_size_eq, utils::memchr, CStrExt, NulError};

pub(crate) const NUL: c_char = b'\0' as c_char;
pub(crate) const EMPTY: [c_char; 1] = [NUL];

/// A borrowed C string.
///
/// # Examples
///
/// Use [cstr](crate::cstr) macro to create a `CStrThin` from a string literal:
///
/// ```
/// use csz::{CStrThin, cstr};
///
/// let s1 = CStrThin::from_bytes_until_nul(b"hello\0").unwrap();
/// let s2 = cstr!("hello");
/// assert_eq!(s1, s2);
/// ```
///
/// `CStrThin` can be used to pass C strings to FFI:
///
/// ```
/// use csz::{CStrThin, cstr};
///
/// // same as *const c_char
/// unsafe extern "C" fn func_c(s: Option<CStrThin>) {
///     assert_eq!(s.unwrap(), c"hello C");
/// }
///
/// unsafe {
///     func_c(Some(cstr!("hello C")));
/// }
/// ```
#[derive(Copy, Clone)]
#[repr(transparent)]
pub struct CStrThin<'a> {
    ptr: NonNull<c_char>,
    phantom: PhantomData<&'a ()>,
}

const_assert_size_eq!(c_char, u8);
const_assert_size_eq!(*const c_char, CStrThin);
const_assert_size_eq!(*const c_char, Option<CStrThin>);

impl<'a> CStrThin<'a> {
    /// Creates a `CStrThin` reference from a raw C string pointer.
    ///
    /// # Safety
    ///
    /// The pointer must be non-null and point to a valid C string with nul terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// use core::ffi::c_char;
    /// use csz::{CStrThin, cstr};
    ///
    /// unsafe extern "C" fn func_c() -> *const c_char {
    ///     c"hello".as_ptr()
    /// }
    ///
    /// let s = unsafe { CStrThin::from_ptr(func_c()) };
    /// assert_eq!(s.to_str(), Ok("hello"));
    /// ```
    #[inline(always)]
    pub const unsafe fn from_ptr(ptr: *const c_char) -> Self {
        Self {
            ptr: unsafe { NonNull::new_unchecked(ptr.cast_mut()) },
            phantom: PhantomData,
        }
    }

    /// Returns the inner pointer to this C string.
    ///
    /// The returned pointer will be valid for as long as `self` is, and points to a contiguous
    /// region of memory terminated with a nul byte to represent the end of the string.
    ///
    /// # Examples
    ///
    /// ```
    /// use core::ffi::{c_char, CStr};
    /// use csz::cstr;
    ///
    /// unsafe extern "C" fn func_c(s: *const c_char) {
    ///     let s = unsafe { CStr::from_ptr(s) };
    ///     assert_eq!(s, c"hello");
    /// }
    ///
    /// unsafe {
    ///     func_c(cstr!("hello").as_ptr());
    /// }
    /// ```
    #[inline(always)]
    pub const fn as_ptr(self) -> *const c_char {
        self.ptr.as_ptr()
    }

    /// Returns `true` if this C string has a length of 0.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let s = CStrThin::from_bytes_until_nul(b"\0").unwrap();
    /// assert!(s.is_empty());
    ///
    /// let s = CStrThin::from_bytes_until_nul(b"123\0").unwrap();
    /// assert!(!s.is_empty());
    /// ```
    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        unsafe { *self.as_ptr() == NUL }
    }

    /// Calculate the length of a C string, excluding the nul terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"123456\0";
    /// let s = CStrThin::from_bytes_until_nul(bytes).unwrap();
    /// assert_eq!(bytes.len(), 7);
    /// assert_eq!(s.count_bytes(), 6);
    /// ```
    #[inline(always)]
    pub fn count_bytes(self) -> usize {
        unsafe { ffi::strlen(self.as_ptr()) }
    }

    /// Returns an iterator over bytes of this C string, **without** the nul terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let bytes = cstr!("hello").bytes();
    /// assert!(bytes.eq(*b"hello"));
    /// ```
    #[inline(always)]
    pub const fn bytes(self) -> Bytes<'a> {
        Bytes::new(self)
    }

    /// Returns an iterator over bytes of this C string, **with** the nul terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let bytes = cstr!("hello").bytes_with_nul();
    /// assert!(bytes.eq(*b"hello\0"));
    /// ```
    #[inline(always)]
    pub const fn bytes_with_nul(self) -> BytesWithNul<'a> {
        BytesWithNul::new(self)
    }

    /// Returns an iterator over the chars of this C string.
    ///
    /// Any invalid UTF-8 sequences are replaced with [`U+FFFD REPLACEMENT CHARACTER`][U+FFFD].
    ///
    /// It’s important to remember that char represents a Unicode Scalar Value,
    /// and might not match your idea of what a ‘character’ is. Iteration over
    /// grapheme clusters may be what you actually want. This functionality is
    /// not provided by this library, check crates.io instead.
    ///
    /// [U+FFFD]: core::char::REPLACEMENT_CHARACTER
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let word = cstr!("cup");
    /// assert_eq!(3, word.chars().count());
    ///
    /// let mut chars = word.chars();
    /// assert_eq!(chars.next(), Some('c'));
    /// assert_eq!(chars.next(), Some('u'));
    /// assert_eq!(chars.next(), Some('p'));
    /// assert_eq!(chars.next(), None);
    /// ```
    ///
    /// Invalid UTF-8 character:
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let word = CStrThin::from_bytes_with_nul(b"inva\x83lid\0").unwrap();
    /// assert_eq!(8, word.chars().count());
    ///
    /// let mut chars = word.chars();
    /// assert_eq!(chars.next(), Some('i'));
    /// assert_eq!(chars.next(), Some('n'));
    /// assert_eq!(chars.next(), Some('v'));
    /// assert_eq!(chars.next(), Some('a'));
    /// assert_eq!(chars.next(), Some(char::REPLACEMENT_CHARACTER));
    /// assert_eq!(chars.next(), Some('l'));
    /// assert_eq!(chars.next(), Some('i'));
    /// assert_eq!(chars.next(), Some('d'));
    /// assert_eq!(chars.next(), None);
    /// ```
    ///
    /// Remember, [char](core::primitive::char) s might not match your
    /// intuition about characters:
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let y = cstr!("y̆");
    /// let mut chars = y.chars();
    /// assert_eq!(chars.next(), Some('y')); // not 'y̆'
    /// assert_eq!(chars.next(), Some('\u{0306}'));
    /// assert_eq!(chars.next(), None);
    /// ```
    #[inline(always)]
    pub const fn chars(self) -> Chars<'a> {
        Chars::new(self)
    }

    /// Converts this C string to a byte slice **without** nul terminator.
    ///
    /// This method will calculate the length of this C string to create a byte slice.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"123456\0";
    /// let s = CStrThin::from_bytes_until_nul(bytes).unwrap();
    /// assert_eq!(s.to_bytes(), b"123456");
    /// ```
    #[inline(always)]
    pub fn to_bytes(self) -> &'a [u8] {
        unsafe { slice::from_raw_parts(self.as_ptr().cast(), self.count_bytes()) }
    }

    /// Converts this C string to a byte slice **with** nul terminator.
    ///
    /// This method will calculate the length of this C string to create a byte slice.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"123456\0";
    /// let s = CStrThin::from_bytes_until_nul(bytes).unwrap();
    /// assert_eq!(s.to_bytes_with_nul(), b"123456\0");
    /// ```
    #[inline(always)]
    pub fn to_bytes_with_nul(self) -> &'a [u8] {
        unsafe { slice::from_raw_parts(self.as_ptr().cast(), self.count_bytes() + 1) }
    }

    /// Unsafely creates a `CStrThin` reference from a byte slice.
    ///
    /// # Safety
    ///
    /// The provided slice must contain at least one nul terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"foo\0bar\0";
    /// let s = unsafe { CStrThin::from_bytes_until_nul_unchecked(bytes) };
    /// assert_eq!(s.to_bytes(), b"foo");
    /// ```
    #[inline(always)]
    pub const unsafe fn from_bytes_until_nul_unchecked(bytes: &'a [u8]) -> Self {
        unsafe { Self::from_ptr(bytes.as_ptr().cast()) }
    }

    /// Creates a C string reference from a byte slice with at least one nul byte.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"hello\0 world\0";
    /// let s = CStrThin::from_bytes_until_nul(bytes).unwrap();
    /// assert_eq!(s.to_bytes(), b"hello");
    /// ```
    ///
    /// Creating a `CStrThin` without a trailing nul terminator is an error:
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"hello world";
    /// assert!(CStrThin::from_bytes_until_nul(bytes).is_err());
    /// ```
    pub fn from_bytes_until_nul(bytes: &'a [u8]) -> Result<Self, NulError> {
        memchr(0, bytes)
            .map(|_| unsafe { Self::from_bytes_until_nul_unchecked(bytes) })
            .ok_or(NulError(()))
    }

    /// Creates a C string reference from a `c_char` slice with at least one nul byte.
    #[inline(always)]
    pub fn from_slice_until_nul(bytes: &'a [c_char]) -> Result<Self, NulError> {
        let slice = unsafe { slice::from_raw_parts(bytes.as_ptr().cast(), bytes.len()) };
        Self::from_bytes_until_nul(slice)
    }

    /// Creates a C string reference from a byte slice with exactly one nul terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"hello world\0";
    /// let s = CStrThin::from_bytes_with_nul(bytes).unwrap();
    /// assert_eq!(s.to_bytes(), b"hello world");
    /// ```
    ///
    /// Creating a `CStrThin` without a trailing nul terminator is an error:
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"hello world";
    /// assert!(CStrThin::from_bytes_with_nul(bytes).is_err());
    /// ```
    ///
    /// Creating a `CStrThin` with an interior nul byte is an error:
    ///
    /// ```
    /// use csz::CStrThin;
    ///
    /// let bytes = b"hello\0 world\0";
    /// assert!(CStrThin::from_bytes_with_nul(bytes).is_err());
    /// ```
    pub fn from_bytes_with_nul(bytes: &'a [u8]) -> Result<Self, NulError> {
        match memchr(b'\0', bytes) {
            Some(index) if index + 1 == bytes.len() => {
                Ok(unsafe { Self::from_bytes_until_nul_unchecked(bytes) })
            }
            _ => Err(NulError(())),
        }
    }

    /// Converts this thin C string reference to a [CStr] slice.
    ///
    /// ```
    /// use core::ffi::CStr;
    /// use csz::CStrThin;
    ///
    /// let s0 = CStrThin::from_bytes_with_nul(b"banana\0").unwrap();
    /// let s1: &CStr = s0.to_c_str();
    /// assert_eq!(s1.to_bytes(), b"banana");
    /// ```
    #[inline(always)]
    pub fn to_c_str(self) -> &'a CStr {
        unsafe { CStr::from_ptr(self.as_ptr()) }
    }

    /// Yields a <code>&[str]</code> slice if the `CStrThin` contains valid UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let s = cstr!("foobar");
    /// assert_eq!(s.to_str(), Ok("foobar"));
    /// ```
    pub fn to_str(self) -> Result<&'a str, core::str::Utf8Error> {
        core::str::from_utf8(self.to_bytes())
    }

    /// Compares two C strings ignoring case.
    ///
    /// # Examples
    ///
    /// ```
    /// use core::cmp::Ordering;
    /// use csz::cstr;
    ///
    /// let s1 = cstr!("Hello");
    /// let s2 = cstr!("HELLO");
    /// assert_eq!(s1.cmp_ignore_case(s2), Ordering::Equal);
    /// ```
    pub fn cmp_ignore_case(self, other: Self) -> Ordering {
        match unsafe { ffi::strcasecmp(self.as_ptr(), other.as_ptr()) } {
            x if x > 0 => Ordering::Greater,
            x if x < 0 => Ordering::Less,
            _ => Ordering::Equal,
        }
    }

    /// Checks that two C strings are an case-insensitive match.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let s1 = cstr!("foobar");
    /// let s2 = cstr!("fooBAR");
    /// assert!(s1.eq_ignore_case(s2));
    /// ```
    #[inline(always)]
    pub fn eq_ignore_case(self, other: Self) -> bool {
        self.cmp_ignore_case(other).is_eq()
    }

    /// Returns the byte index of the first character of this C string that matches the pattern.
    ///
    /// Returns [None] if the pattern doesn’t match.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let s = cstr!("C string is a sequence of nonzero bytes \
    /// followed by a byte with value zero");
    ///
    /// assert_eq!(s.find(cstr!("sequence")), Some(14));
    /// assert_eq!(s.find(cstr!("nonzero")), Some(26));
    /// assert_eq!(s.find(cstr!("value")), Some(64));
    /// ```
    pub fn find(self, pat: Self) -> Option<usize> {
        // TODO: add Pattern trait
        match unsafe { ffi::strstr(self.as_ptr(), pat.as_ptr()) } {
            p if p.is_null() => None,
            p => Some(unsafe { p.offset_from(self.as_ptr()) as usize }),
        }
    }

    /// Returns `true` if the given pattern matches a sub-string in this C string.
    ///
    /// Returns `false` if it does not.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let bananas = cstr!("bananas");
    ///
    /// assert!(bananas.contains(cstr!("nana")));
    /// assert!(!bananas.contains(cstr!("apples")));
    /// ```
    #[inline(always)]
    pub fn contains(self, pat: Self) -> bool {
        self.find(pat).is_some()
    }

    /// Returns `true` if the given pattern matches a prefix of this C string.
    ///
    /// Returns `false` if it does not.
    ///
    /// # Examples
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let bananas = cstr!("bananas");
    ///
    /// assert!(bananas.starts_with(cstr!("bana")));
    /// assert!(!bananas.starts_with(cstr!("nana")));
    /// ```
    pub fn starts_with(self, pat: Self) -> bool {
        for (s, p) in self.bytes_with_nul().zip(pat.bytes_with_nul()) {
            if p == b'\0' {
                return true;
            } else if s != p || s == b'\0' {
                return false;
            }
        }
        unreachable!();
    }
}

impl Default for CStrThin<'_> {
    fn default() -> Self {
        unsafe { CStrThin::from_ptr(EMPTY.as_ptr()) }
    }
}

impl PartialEq for CStrThin<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl PartialEq<&CStr> for CStrThin<'_> {
    fn eq(&self, other: &&CStr) -> bool {
        self.eq(&other.as_thin())
    }
}

impl PartialEq<CStrThin<'_>> for CStr {
    fn eq(&self, other: &CStrThin) -> bool {
        self.as_thin().eq(other)
    }
}

#[cfg(feature = "alloc")]
impl PartialEq<CString> for CStrThin<'_> {
    fn eq(&self, other: &CString) -> bool {
        self.eq(&other.as_thin())
    }
}

#[cfg(feature = "alloc")]
impl PartialEq<CStrThin<'_>> for CString {
    fn eq(&self, other: &CStrThin) -> bool {
        self.as_thin().eq(other)
    }
}

impl Eq for CStrThin<'_> {}

impl PartialOrd for CStrThin<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialOrd<&CStr> for CStrThin<'_> {
    fn partial_cmp(&self, other: &&CStr) -> Option<Ordering> {
        self.partial_cmp(&other.as_thin())
    }
}

impl PartialOrd<CStrThin<'_>> for CStr {
    fn partial_cmp(&self, other: &CStrThin) -> Option<Ordering> {
        self.as_thin().partial_cmp(other)
    }
}

#[cfg(feature = "alloc")]
impl PartialOrd<CString> for CStrThin<'_> {
    fn partial_cmp(&self, other: &CString) -> Option<Ordering> {
        self.partial_cmp(&other.as_thin())
    }
}

#[cfg(feature = "alloc")]
impl PartialOrd<CStrThin<'_>> for CString {
    fn partial_cmp(&self, other: &CStrThin) -> Option<Ordering> {
        self.as_thin().partial_cmp(other)
    }
}

impl Ord for CStrThin<'_> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        match unsafe { ffi::strcmp(self.as_ptr(), other.as_ptr()) } {
            x if x > 0 => Ordering::Greater,
            x if x < 0 => Ordering::Less,
            _ => Ordering::Equal,
        }
    }
}

impl<'a> From<&'a CStr> for CStrThin<'a> {
    fn from(value: &'a CStr) -> Self {
        unsafe { CStrThin::from_ptr(value.as_ptr()) }
    }
}

impl<'a> From<CStrThin<'a>> for &'a CStr {
    fn from(value: CStrThin<'a>) -> Self {
        unsafe { CStr::from_ptr(value.as_ptr()) }
    }
}

#[cfg(feature = "alloc")]
impl<'a> From<&'a CString> for CStrThin<'a> {
    fn from(value: &'a CString) -> Self {
        value.as_c_str().into()
    }
}

#[cfg(feature = "alloc")]
impl From<CStrThin<'_>> for CString {
    fn from(value: CStrThin) -> Self {
        unsafe { CString::from_vec_unchecked(value.to_bytes_with_nul().to_vec()) }
    }
}

impl fmt::Display for CStrThin<'_> {
    fn fmt(&self, fmt: &mut fmt::Formatter) -> fmt::Result {
        for i in self.chars() {
            fmt.write_char(i)?;
        }
        Ok(())
    }
}

impl fmt::Debug for CStrThin<'_> {
    fn fmt(&self, fmt: &mut fmt::Formatter) -> fmt::Result {
        fmt.write_char('"')?;
        for i in self.chars() {
            fmt::Display::fmt(&i.escape_debug(), fmt)?;
        }
        fmt.write_char('"')
    }
}

impl Hash for CStrThin<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bytes().for_each(|i| state.write_u8(i));
    }
}

/// An iterator over the bytes of a [CStrThin], without the nul terminator.
///
/// This struct is created by the [bytes](CStrThin::bytes) method on [CStrThin].
/// See its documentation for more.
pub struct Bytes<'a> {
    ptr: *const c_char,
    phantom: PhantomData<&'a ()>,
}

impl<'a> Bytes<'a> {
    #[inline(always)]
    const fn new(s: CStrThin<'a>) -> Self {
        Self {
            ptr: s.as_ptr(),
            phantom: PhantomData,
        }
    }
}

impl Iterator for Bytes<'_> {
    type Item = u8;

    fn next(&mut self) -> Option<Self::Item> {
        match unsafe { self.ptr.read() } {
            0 => None,
            c => {
                self.ptr = unsafe { self.ptr.add(1) };
                Some(c as u8)
            }
        }
    }
}

/// An iterator over the bytes of a [CStrThin], with the nul terminator.
///
/// This struct is created by the [bytes_with_nul](CStrThin::bytes_with_nul) method on [CStrThin].
/// See its documentation for more.
pub struct BytesWithNul<'a> {
    ptr: *const c_char,
    phantom: PhantomData<&'a ()>,
}

impl<'a> BytesWithNul<'a> {
    #[inline(always)]
    const fn new(s: CStrThin<'a>) -> Self {
        Self {
            ptr: s.as_ptr(),
            phantom: PhantomData,
        }
    }
}

impl Iterator for BytesWithNul<'_> {
    type Item = u8;

    fn next(&mut self) -> Option<Self::Item> {
        if self.ptr.is_null() {
            return None;
        }
        match unsafe { self.ptr.read() } {
            0 => {
                self.ptr = ptr::null();
                Some(b'\0')
            }
            c => {
                self.ptr = unsafe { self.ptr.add(1) };
                Some(c as u8)
            }
        }
    }
}

/// An iterator over the [char](core::primitive::char)s of a C string.
///
/// Any invalid UTF-8 sequences are replaced with [`U+FFFD REPLACEMENT CHARACTER`][U+FFFD].
///
/// This struct is created by the [chars](core::primitive::char) method on [CStrThin].
/// See its documentation for more.
///
/// [U+FFFD]: core::char::REPLACEMENT_CHARACTER
pub struct Chars<'a> {
    bytes: Bytes<'a>,
}

impl<'a> Chars<'a> {
    #[inline(always)]
    const fn new(s: CStrThin<'a>) -> Self {
        Self { bytes: s.bytes() }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// This has the same lifetime as the original slice, and so the iterator
    /// can continue to be used while this exists.
    ///
    /// ```
    /// use csz::cstr;
    ///
    /// let mut chars = cstr!("abc").chars();
    ///
    /// assert_eq!(chars.as_thin().to_bytes(), b"abc");
    /// chars.next();
    /// assert_eq!(chars.as_thin().to_bytes(), b"bc");
    /// chars.next();
    /// chars.next();
    /// assert_eq!(chars.as_thin().to_bytes(), b"");
    /// ```
    pub fn as_thin(&self) -> CStrThin<'a> {
        unsafe { CStrThin::from_ptr(self.bytes.ptr) }
    }
}

impl Iterator for Chars<'_> {
    type Item = char;

    fn next(&mut self) -> Option<Self::Item> {
        let mut byte = [0; 4];
        byte[0] = self.bytes.next()?;
        let (l, mask) = match byte[0] {
            0x00..=0x7f => return Some(char::from(byte[0])),
            0x80..=0xbf => return Some(char::REPLACEMENT_CHARACTER),
            0xc0..=0xdf => (2, 0x1f),
            0xe0..=0xef => (3, 0x0f),
            0xf0..=0xf7 => (4, 0x07),
            0xf8..=0xff => return Some(char::REPLACEMENT_CHARACTER),
        };
        for i in &mut byte[1..l] {
            match self.bytes.next() {
                Some(b) => *i = b,
                None => return Some(char::REPLACEMENT_CHARACTER),
            }
        }
        let mut raw = (byte[0] & mask) as u32;
        for i in &byte[1..l] {
            if *i & 0xc0 != 0x80 {
                return Some(char::REPLACEMENT_CHARACTER);
            }
            raw = (raw << 6) | (*i & 0x3f) as u32;
        }
        Some(char::from_u32(raw).unwrap_or(char::REPLACEMENT_CHARACTER))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::{format, string::ToString};

    use crate::cstr;

    #[test]
    fn to_bytes() {
        let s = unsafe { CStrThin::from_bytes_until_nul_unchecked(b"123abc\0") };
        assert_eq!(s.to_bytes(), b"123abc");
        assert_eq!(s.to_bytes_with_nul(), b"123abc\0");
    }

    #[test]
    fn display() {
        let s1 = format!("{}", cstr!("foo\x1b123"));
        let s2 = "foo\x1b123".to_string();
        assert_eq!(s1, s2);
    }

    #[test]
    fn debug() {
        let s1 = format!("{:?}", cstr!("foo\x1b123"));
        let s2 = format!("{:?}", "foo\x1b123");
        assert_eq!(s1, s2);
    }

    #[test]
    fn chars() {
        let s = cstr!("\u{40}\u{0440}\u{10040}");
        let mut chars = s.chars();
        assert_eq!(chars.next(), Some('@'));
        assert_eq!(chars.next(), Some('р'));
        assert_eq!(chars.next(), Some('𐁀'));
        assert_eq!(chars.next(), None);
    }

    #[test]
    fn chars_invalid() {
        fn chars(slice: &[u8]) -> Chars<'_> {
            CStrThin::from_bytes_with_nul(slice).unwrap().chars()
        }

        let mut it = chars(b"1\x802\xff3\0");
        assert_eq!(it.next(), Some('1'));
        assert_eq!(it.next(), Some(char::REPLACEMENT_CHARACTER));
        assert_eq!(it.next(), Some('2'));
        assert_eq!(it.next(), Some(char::REPLACEMENT_CHARACTER));
        assert_eq!(it.next(), Some('3'));
        assert_eq!(it.next(), None);

        let mut it = chars(b"1\xc0\x402\0");
        assert_eq!(it.next(), Some('1'));
        assert_eq!(it.next(), Some(char::REPLACEMENT_CHARACTER));
        assert_eq!(it.next(), Some('2'));
        assert_eq!(it.next(), None);

        let mut it = chars(b"1\xe0\x80\xff2\0");
        assert_eq!(it.next(), Some('1'));
        assert_eq!(it.next(), Some(char::REPLACEMENT_CHARACTER));
        assert_eq!(it.next(), Some('2'));
        assert_eq!(it.next(), None);

        let mut it = chars(b"1\xe0\x10\x802\0");
        assert_eq!(it.next(), Some('1'));
        assert_eq!(it.next(), Some(char::REPLACEMENT_CHARACTER));
        assert_eq!(it.next(), Some('2'));
        assert_eq!(it.next(), None);

        let mut it = chars(b"1\xf0\x80\x80\x7f2\0");
        assert_eq!(it.next(), Some('1'));
        assert_eq!(it.next(), Some(char::REPLACEMENT_CHARACTER));
        assert_eq!(it.next(), Some('2'));
        assert_eq!(it.next(), None);

        let mut it = chars(b"1\xf0\x0f\x80\x802\0");
        assert_eq!(it.next(), Some('1'));
        assert_eq!(it.next(), Some(char::REPLACEMENT_CHARACTER));
        assert_eq!(it.next(), Some('2'));
        assert_eq!(it.next(), None);
    }

    #[test]
    fn starts_with() {
        assert!(cstr!("").starts_with(cstr!("")));
        assert!(cstr!("123").starts_with(cstr!("")));
        assert!(cstr!("123").starts_with(cstr!("1")));
        assert!(cstr!("123").starts_with(cstr!("123")));
        assert!(cstr!("123abc").starts_with(cstr!("123")));
        assert!(cstr!("123abc").starts_with(cstr!("123abc")));
        assert!(!cstr!("123abc").starts_with(cstr!("abc")));
        assert!(!cstr!("1").starts_with(cstr!("123")));
    }
}
