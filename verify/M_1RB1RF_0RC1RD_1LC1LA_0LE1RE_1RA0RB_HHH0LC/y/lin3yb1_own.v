(* lin3yb1_own (stage lin3yb1, by hand): THE LINE LEVEL'S OWN NUMBERS, k = level N = 1 mod 4, k >= 9.
   rootC k   : the root date, the first date whose root row does not fit (lin3h68_root.rootDateL true).
   rootM k   : the root's last call m, rootC = 4m+12+t; rootT k = t <= 3.
   own_facts : for EVERY such level: the opening, room and limit up to the root, the depth, C + 3 <= lastTurnL, and the sizes of all three endings, for CR = C or C+1.
   These were tests of a stored record (classT, roomT, sizeT, zeroT0); here they are theorems.  No level, no step bound, not a statement that the machine never halts. *)
From L3 Require lin3h68_root lin3e671_law lin3e699_guard lin3e35_kap lin3e83_law lin3e137_cnt lin3h92_meter lin3h94_tail lin3h05_origin lin3h17_e546_gate lin3h18_room lin3v06_coarse lin3v20_room lin3w10_size lin3w48_c_y01g_num lin3x05_shape lin3xu7_open lin3ex6_open lin3x03_mid lin3xv1_margin lin3xw5_facts lin3xs6_z_x31_line lin3xs6_z_x14_line.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation P0K := lin3e35_kap.P0K.
Local Notation rootLimit := (@lin3h17_e546_gate.rootLimit true).
Definition rootC (k:nat) : nat := lin3h68_root.rootDateL true k.
Definition rootM (k:nat) : nat := (rootC k-12)/4.
Definition rootT (k:nat) : nat := (rootC k-12) mod 4.
Local Opaque lin3h68_root.rootDateL lin3e671_law.rootDate lastTurnL lin3e699_guard.lastTurn P0K.
Theorem own_over k : 7<=k -> lin3h68_root.firstOverL true k (rootC k).
Proof. exact (lin3h68_root.root_dateL true k). Qed.
Section Own.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation Q := (lastTurnL (level n)).
Local Notation F := (4^(5+z)).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Lemma own_big : 2*(8*k+64)<=C.
Proof. pose proof (lin3x05_shape.root_big n z Kz). pose proof (lin3h68_root.date_window true k ltac:(lia)). unfold rootC. lia. Qed.
Theorem own_date : C=lin3x03_mid.cutDate m (rootT k) /\ rootT k<=3.
Proof.
 pose proof own_big as B. unfold rootT,rootM,lin3x03_mid.cutDate. pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma own_eq : C=4*m+12+rootT k. Proof. pose proof (proj1 own_date) as E. unfold lin3x03_mid.cutDate in E. lia. Qed.
Lemma own_depth : k<=16*m+43. Proof. pose proof own_big. pose proof own_eq. pose proof (proj2 own_date). lia. Qed.
(* sizes in F = 4^(k-2): root 3.31 .. 3.32, last turn 3.40 .. 3.42 *)
Lemma own_band : 331*F<=100*C /\ 100*C<=332*F+100 /\ 340*F<=100*Q /\ 861*Q<=2944*F /\ 3*P0K k+11=368*F /\ 1024*(z+1)<=F.
Proof.
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4.
 pose proof (lin3v06_coarse.level_system n z Kz) as (P1 & P2 & _). cbv zeta in P1,P2.
 pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. fold C in W. pose proof (lin3xw5_facts.past_regular k ltac:(lia)) as L.
 pose proof (lin3v20_room.last_small k ltac:(lia)) as S. change (lin3e83_law.pK k) with (Z.of_nat (P0K k)) in S.
 revert D1 D2 D3 P1 P2 W L S. generalize (lin3e671_law.rootDate k) (lin3e699_guard.lastTurn k) F (P0K k) Q C. clear. intros. lia.
Qed.
Lemma own_early : C+3<=Q.
Proof. pose proof (lin3xv1_margin.root_margin k ltac:(lia)). pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. fold C in W. pose proof (lin3xw5_facts.past_regular k ltac:(lia)). lia. Qed.
Theorem own_open : lin3ex6_open.openReady k.
Proof. clear Kz. intros _ M. exact (lin3xu7_open.open_line k ltac:(lia) M). Qed.
Hypothesis K41 : k mod 4=1.
Theorem own_room q : q<=C -> lin3h05_origin.roomAtO true n q.
Proof.
 intro H. pose proof own_band as (_ & B2 & _ & _ & B5 & B6). pose proof own_early as E. pose proof (lin3v20_room.line_room n K41 K9) as R1. cbv zeta in R1. destruct R1 as (R1 & _).
 apply lin3h18_room.exact_roomO;[lia| |lia]. change (lin3e83_law.pK k) with (Z.of_nat (P0K k)). revert B2 B5 B6 H Kz. generalize F (P0K k) C k. clear. intros. lia.
Qed.
Theorem own_limit q : q<C -> rootLimit k q.
Proof. exact (proj1 (own_over k ltac:(lia)) q). Qed.
(* the count of turns left, e = 0 at the last turn, 2 after a late one *)
Lemma own_turns e : e<=2 -> let u:=lin3h94_tail.turnsLeftO true (S n) (18+e+4*Q) in 160*F<=100*u /\ 100*u<=180*F /\ 1530*F<=100*u+400*Q.
Proof.
 intros E u. pose proof own_band as (_ & _ & B3 & B4 & _ & B6). pose proof (lin3w10_size.cntO_bounds (S n)) as Cn.
 replace (S n+2) with (S (5+z)) in Cn by (unfold level in Kz;lia). rewrite Nat.pow_succ_r' in Cn.
 assert (En:n=z+3 /\ 2<=z) by (unfold level in Kz;unfold level in K9;lia).
 pose proof (lin3w48_c_y01g_num.turns_at n (18+e+4*Q)) as T. fold u in T.
 clearbody u. revert Cn T B3 B4 B6 E En. generalize (lin3e137_cnt.cntA (S n) true) F Q. clear. intros c F Q Cn T B3 B4 B6 E En.
 specialize (T ltac:(lia)). lia.
Qed.
Theorem own_full CR : C<=CR<=S C -> lin3xs6_z_x31_line.sizesFull n z CR.
Proof.
 intro H. pose proof own_band as (_ & B2 & _ & B4 & B5 & B6). pose proof own_early as E. pose proof (own_turns 0 ltac:(lia)) as T. cbv zeta in T.
 assert (Ep:S (S (lin3h05_origin.pairsO true Q))=18+0+4*Q) by (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];lia).
 unfold lin3xs6_z_x31_line.sizesFull. rewrite Ep. revert B2 B4 B5 B6 E T H. generalize (lin3h94_tail.turnsLeftO true (S n) (18+0+4*Q)) F (P0K k) Q C. clear. intros. lia.
Qed.
Theorem own_lift CR : C<=CR<=S C -> lin3xs6_z_x14_line.sizesLift n z CR.
Proof.
 intro H. pose proof own_band as (_ & B2 & _ & B4 & B5 & B6). pose proof own_early as E. pose proof (own_turns 2 ltac:(lia)) as T. cbv zeta in T.
 assert (Ep:S (S (S (S (lin3h05_origin.pairsO true Q))))=18+2+4*Q) by (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];lia).
 pose proof own_big as B. unfold lin3xs6_z_x14_line.sizesLift. rewrite Ep. revert B B2 B4 B5 B6 E T H. generalize (lin3h94_tail.turnsLeftO true (S n) (18+2+4*Q)) F (P0K k) Q C. clear. intros. lia.
Qed.
End Own.
