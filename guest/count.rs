// SPDX-License-Identifier: GPL-2.0-only
//! COUNT WORDS: how many words and letters, and the longest one; the same start piece and requests as in C.
#![no_std]
use core::{ffi::{c_char, c_int, CStr}, panic::PanicInfo};
extern "C" { fn say(text: *const c_char); fn print(p: *const u8, n: usize); fn say_number(n: i64); fn must_failed(what: *const c_char, file: *const c_char, line: c_int) -> !; }
#[panic_handler]
fn panic(i: &PanicInfo) -> ! { unsafe { must_failed(c"panic".as_ptr(), c"count.rs".as_ptr(), i.location().map_or(0, |l| l.line() as c_int)) } }
#[no_mangle]
pub extern "C" fn main(argc: c_int, argv: *const *const c_char) -> c_int {
    let words = (1..argc as usize).map(|i| unsafe { CStr::from_ptr(*argv.add(i)) }.to_bytes());
    let letters: usize = words.clone().map(|w| w.len()).sum();
    let longest = words.clone().max_by_key(|w| w.len()).unwrap();      // no word: it ends here, with the line
    unsafe {
        say_number(words.count() as i64); say(c" words, ".as_ptr()); say_number(letters as i64); say(c" letters, the longest is ".as_ptr());
        print(longest.as_ptr(), longest.len()); say(c"\n".as_ptr());
    }
    0
}
