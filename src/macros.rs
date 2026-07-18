macro_rules! const_assert {
    ($x:expr $(,)?) => {
        const _: [(); 0 / {
            const X: bool = $x;
            X as usize
        }] = [];
    };
}
pub(super) use const_assert;

macro_rules! const_assert_eq {
    ($lhs:expr, $rhs:expr $(,)?) => {
        $crate::macros::const_assert!($lhs == $rhs);
    };
}
pub(super) use const_assert_eq;

macro_rules! const_assert_size_eq {
    ($lhs:ty, $rhs:ty $(,)?) => {
        $crate::macros::const_assert_eq! {
            core::mem::size_of::<$lhs>(),
            core::mem::size_of::<$rhs>(),
        }
    };
}
pub(super) use const_assert_size_eq;

/// Creates a [CStrThin](crate::CStrThin) from a string literal.
///
/// # Examples
///
/// ```
/// use csz::{CStrThin, cstr};
///
/// let s1 = CStrThin::from_bytes_until_nul(b"hello\0").unwrap();
/// let s2 = cstr!("hello");
/// assert_eq!(s1, s2);
/// ```
#[macro_export]
macro_rules! cstr {
    ($s:literal) => {
        unsafe { $crate::CStrThin::from_bytes_until_nul_unchecked(concat!($s, "\0").as_bytes()) }
    };
}

/// This macro delegates methods from `CStrThin` to other string types.
///
/// The API with `&CStrThin` is not well supported by stacked borrows aliasing model but the Deref
/// trait cannot be implemented for other string types without `&CStrThin`. This macro reduces some
/// boilerplate code by implementing methods from `CStrThin` for other string types.
macro_rules! delegate_thin {
    () => {
        /// Returns the inner pointer to this C string.
        ///
        /// See [CStrThin::as_ptr].
        #[inline(always)]
        pub const fn as_ptr(&self) -> *const ::core::ffi::c_char {
            self.as_thin().as_ptr()
        }

        /// Returns `true` if this C string has a length of 0.
        ///
        /// See [CStrThin::is_empty].
        #[inline(always)]
        pub const fn is_empty(&self) -> bool {
            self.as_thin().is_empty()
        }

        /// Calculate the length of a C string, excluding the nul terminator.
        ///
        /// See [CStrThin::count_bytes].
        #[inline(always)]
        pub fn count_bytes(&self) -> usize {
            self.as_thin().count_bytes()
        }

        /// Returns an iterator over bytes of this C string, **without** the nul terminator.
        ///
        /// See [CStrThin::bytes].
        #[inline(always)]
        pub const fn bytes(&self) -> $crate::thin::Bytes<'_> {
            self.as_thin().bytes()
        }

        /// Returns an iterator over bytes of this C string, **with** the nul terminator.
        ///
        /// See [CStrThin::bytes_with_nul].
        #[inline(always)]
        pub const fn bytes_with_nul(&self) -> $crate::thin::BytesWithNul<'_> {
            self.as_thin().bytes_with_nul()
        }

        /// Returns an iterator over the chars of this C string.
        ///
        /// See [CStrThin::chars].
        #[inline(always)]
        pub const fn chars(&self) -> $crate::thin::Chars<'_> {
            self.as_thin().chars()
        }

        /// Converts this C string to a byte slice **without** nul terminator.
        ///
        /// See [CStrThin::to_bytes].
        #[inline(always)]
        pub fn to_bytes(&self) -> &[u8] {
            self.as_thin().to_bytes()
        }

        /// Converts this C string to a byte slice **with** nul terminator.
        ///
        /// See [CStrThin::to_bytes_with_nul].
        #[inline(always)]
        pub fn to_bytes_with_nul(&self) -> &[u8] {
            self.as_thin().to_bytes_with_nul()
        }

        /// Converts this thin C string reference to a [CStr] slice.
        ///
        /// See [CStrThin::to_c_str].
        #[inline(always)]
        pub fn to_c_str(&self) -> &::core::ffi::CStr {
            self.as_thin().to_c_str()
        }

        /// Yields a <code>&[str]</code> slice if this string is a valid UTF-8 string.
        ///
        /// See [CStrThin::to_str].
        #[inline(always)]
        pub fn to_str(&self) -> Result<&str, ::core::str::Utf8Error> {
            self.as_thin().to_str()
        }

        /// Compares two C strings ignoring case.
        ///
        /// See [CStrThin::cmp_ignore_case].
        #[inline(always)]
        pub fn cmp_ignore_case(&self, other: $crate::thin::CStrThin) -> ::core::cmp::Ordering {
            self.as_thin().cmp_ignore_case(other)
        }

        /// Checks that two C strings are an case-insensitive match.
        ///
        /// See [CStrThin::eq_ignore_case].
        #[inline(always)]
        pub fn eq_ignore_case(&self, other: $crate::thin::CStrThin) -> bool {
            self.as_thin().eq_ignore_case(other)
        }

        /// Returns the byte index of the first character of this C string that matches the pattern.
        ///
        /// See [CStrThin::find].
        #[inline(always)]
        pub fn find(&self, pat: $crate::thin::CStrThin) -> Option<usize> {
            self.as_thin().find(pat)
        }

        /// Returns `true` if the given pattern matches a sub-string in this C string.
        ///
        /// See [CStrThin::contains].
        #[inline(always)]
        pub fn contains(&self, pat: $crate::thin::CStrThin) -> bool {
            self.as_thin().contains(pat)
        }

        /// Returns `true` if the given pattern matches a prefix of this C string.
        ///
        /// See [CStrThin::starts_with].
        #[inline(always)]
        pub fn starts_with(&self, pat: $crate::thin::CStrThin) -> bool {
            self.as_thin().starts_with(pat)
        }
    };
}
pub(super) use delegate_thin;

#[cfg(test)]
mod tests {
    use crate::CStrThin;

    const_assert!(true);
    const_assert_eq!(1, 1);
    const_assert_size_eq!(u8, u8);

    const _: CStrThin = cstr!("abcd");
}
