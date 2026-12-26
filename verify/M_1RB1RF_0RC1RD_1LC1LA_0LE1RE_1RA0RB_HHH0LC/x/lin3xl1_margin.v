(* lin3xl1_margin (written by work/lin3xl1/mk.py): the thin tests of level 232 (first argument = LEVEL VALUE 232), bracketed: accepted with the value moved by c / 10^12, refused at c + 1.
   t1 stop Four, near edge X/y = 5*256*1021.  t2 stop Four, slack edge X/y = 15*1021*256*1021/4.  t3 root: the saved gap, AP at C/2-2 (asked over a First root).
   plain: the tests as the checker states them. *)
From Coq Require Import Arith List ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3i04_start.
From L3 Require Import lin3r_rules lin3e221_loop lin3e27_geo lin3e695_law lin3i23_num lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3y03_num lin3y03_level lin3y03_gap.
Local Open Scope Z_scope.
Definition k := 232%nat.
Definition Q := 10146685712530718538634735677163045176051926529722695398587717267581243270646564719394417042631310944924597057849859054364400685129264566901.
Definition C := 9872388203547129803173992291775185229794524295171076852482646838587395156389671258676192751211914204338652864453901204498137367597147010650.
(* c / S = the factor by which the tested value is moved towards its edge *)
Definition S := 1000000000000.
Definition t1 (c:Z) := ltT k Q (5*256*1021*c) S.
Definition t2 (c:Z) := geT k Q (15*1021*256*1021*S) (4*c).
Definition t3 (c:Z) := leZ (powU2 k (lam2*2^35*c)) (pairD (C/2-2) (lam2^4*lowY k*S)).
Lemma plain : (stopT k Four Q, rootT k First C, gapT k C)=(true,true,true). Proof. vm_compute. reflexivity. Qed.
Lemma stop_edge : (t1 S, t1 50790172605012, t1 50790172605013)=(true,true,false). Proof. vm_compute. reflexivity. Qed.
Lemma stop_far : (t2 S, t2 15076735532188, t2 15076735532189)=(true,true,false). Proof. vm_compute. reflexivity. Qed.
Lemma gap_edge : (t3 S, t3 252671086923637, t3 252671086923638)=(true,true,false). Proof. vm_compute. reflexivity. Qed.
