(* lin3xn5_margin (written by work/lin3xn5/mk.py): the thin tests of level 256 (first argument = LEVEL VALUE 256), bracketed: accepted with the value moved by c / 10^12, refused at c + 1.
   t1 stop Four, near edge X/y = 5*256*1021.  t2 stop Four, slack edge X/y = 15*1021*256*1021/4.  t3 root: the saved gap, AP at C/2-1, C odd (asked over a First root).  t4 root safe at C-1 (limitP).
   plain: the tests as the checker states them. *)
From Coq Require Import Arith List ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3i04_start.
From L3 Require Import lin3r_rules lin3e221_loop lin3e27_geo lin3e695_law lin3i23_num lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3y03_num lin3y03_level lin3y03_gap.
Local Open Scope Z_scope.
Definition k := 256%nat.
Definition Q := 2856038124624929981649197611287818606406112827339816873879399972965968830165619326618595368834598062919385189544294135673951814239530834162501875937583681.
Definition C := 2778830239671983387397273281556021926055754245579553230455805350985770797270462856443029364424535957385535511692982784683835921972938441603011837232728973.
(* c / S = the factor by which the tested value is moved towards its edge *)
Definition S := 1000000000000.
Definition t1 (c:Z) := ltT k Q (5*256*1021*c) S.
Definition t2 (c:Z) := geT k Q (15*1021*256*1021*S) (4*c).
Definition t3 (c:Z) := leZ (powU2 k (lam2*2^35*c)) (pairD (C/2-1) (lam2^3*lowY k*S)).
Definition t4 (c:Z) := leZ (pairU (C/2) (massY k*c)) (powD2 k (lin3i04_start.N2*S)).
Lemma plain : (stopT k Four Q, rootT k First C, gapT k C)=(true,true,true). Proof. vm_compute. reflexivity. Qed.
Lemma stop_edge : (t1 S, t1 48121287354800, t1 48121287354801)=(true,true,false). Proof. vm_compute. reflexivity. Qed.
Lemma stop_far : (t2 S, t2 15912915927499, t2 15912915927500)=(true,true,false). Proof. vm_compute. reflexivity. Qed.
Lemma gap_edge : (t3 S, t3 15701607138098109524, t3 15701607138098109525)=(true,true,false). Proof. vm_compute. reflexivity. Qed.
Lemma safe_edge : (t4 S, t4 33991807839761, t4 33991807839762)=(true,true,false). Proof. vm_compute. reflexivity. Qed.
