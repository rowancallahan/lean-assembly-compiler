/* skiplog.h -- "what it does not know, it skips -- never a silent gap".
 * Any reader or painter that hits something it does not implement calls
 * skip_note() with a short name for the thing it skipped. Deduplicated
 * notes are printed as one line at program end by skip_report().
 */
#ifndef VIEWER_SKIPLOG_H
#define VIEWER_SKIPLOG_H

void skip_note(const char *what);
/* Prints "not drawn: a, b, c\n" to stdout if anything was noted, and
 * nothing at all if the list is empty. */
void skip_report(void);

#endif
