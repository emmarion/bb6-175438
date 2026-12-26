(* lin3ya0_z_xe2_reg: lin3xe2_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3ex4_pass lin3xs6_z_ex4_pass lin3xd7_root lin3ya0_z_xd7_root lin3w54_wfast lin3ya0_z_w54_wfast lin3w54_wlevel lin3ya0_z_w54_wlevel lin3w48_c_w18_low lin3ya0_z_w48_c_w18_low lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3e668_law lin3e671_law lin3e695_law lin3e670_initial lin3e699_guard lin3i22_rear lin3i45_band lin3v05_end lin3w12_rowg lin3xs6_z_w12_rowg lin3w01_ties lin3w23_marker lin3w13_rootg lin3e565_tail lin3e653_start lin3f27_link lin3xs6_z_f27_link lin3xe2_rows lin3xs6_z_xe2_rows lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3xe2_face lin3xs6_z_xe2_face lin3xe2_root lin3xs6_z_xe2_root lin3e20_zone lin3e223_place lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w03_size lin3xs6_z_w03_size lin3i48_level.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xe2_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation F1 := lin3f27_link.F1.
Definition twoT k (X F U:Z) (kd:twoKind) (e:ent) : bool := match kd with
 | TwoPaid => lin3w48_c_w12_level.bigT k U &&& cutE e U (F+1)%Z X | TwoOdd => oddF k X F U | TwoEven => lin3ya0_z_w54_wfast.evenRowE k e U (F+1)%Z X end.
Definition uniRowsT (k z:nat) (r:UniLevel) : bool :=
 let X:=scaleT k in let F:=((uC r-12)/4)%Z in let tb:=table k X (3+z) in let U2:=fst (uTwo r) in let k2:=snd (uTwo r) in
 match uRows r with nil => false | (U3,k3)::us =>
  let M4:=((U3-9)/4)%Z in let vs:=fill (S z) M4 us in let M3:=((U2-9)/4)%Z in let f2:=twoFront k2 U2 in let f3:=nextF f2 U3 M3 k3 in
  (9<=?U2)%Z &&& twoT k X F U2 k2 (getE k X tb 0) &&& thirdT k X U3 M3 k3 (getE k X tb 1) &&& endT f3 (upF f3 M4 vs) &&& upT k X (getE k X tb) 0 M4 vs end.
Definition uniSizeT (k z:nat) (r:UniLevel) : bool :=
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& (Z.of_nat z+16<=?Z.of_nat z+16)%Z &&& (2*(8*Z.of_nat k+64)<=?uC r)%Z.
Definition uniLevelT (n0 z:nat) (r:UniLevel) : bool := let k:=level (S n0) in
 uniStopR k (uS r) &&& uniRootR (uR r) &&& uniSizeT k z r &&& stopT k (uS r) (uQ r) &&& rootT k (uR r) (uC r) &&& uniRowsT k z r.
Theorem two_ok k X F U kd : 7<=k -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F -> twoT k X F U kd (direct k X 0)=true -> exists w2,secondIs k U (twoFront kd U) w2.
Proof.
 intros K EX EF T. destruct kd;cbn [twoT twoFront] in *.
 - apply lin3y03_num.both in T. destruct T as (B & T). rewrite cut_e in T. eexists. exact (second_paid k X F U K EX EF B T).
 - rewrite odd_eq in T. eexists. exact (second_unpaid k U _ (lin3ya0_z_xd7_root.low_odd k X F U K EX EF T)).
 - rewrite lin3ya0_z_w54_wfast.evenRow_e in T. eexists. exact (second_unpaid k U _ (lin3ya0_z_xd7_root.low_even2 k X F U K EX EF T)).
Qed.
Theorem uni_rows k z r : 7<=k -> k=z+7 -> (Z.of_nat k<=Z.of_nat k)%Z -> Z.of_nat (finalK k)=((uC r-12)/4)%Z -> uniRowsT k z r=true ->
 exists w2 U2 f2 fs,secondIs k U2 f2 w2 /\ lin3xe2_rows.okTail k z /\
  (forall f,lin3xs6_z_w03_size.rowsAll2 10 (lin3e20_zone.Pnx (lin3e223_place.upperP k)) (f,3) (lin3xe2_face.rowsV k z w2) fs) /\ (forall g,fst (List.last fs g)=F1).
Proof.
 intros K Kz Kb EF T. unfold uniRowsT in T. cbv zeta in T. destruct (uRows r) as [|[U3 k3] us];[discriminate T|].
 destruct (uTwo r) as [U2 k2]. cbn [fst snd] in T. rewrite !get_eq in T. pose proof (scale_ok k) as EX.
 apply lin3y03_num.both in T. destruct T as (T & Tu). apply lin3y03_num.both in T. destruct T as (T & Te). apply lin3y03_num.both in T. destruct T as (T & T3). apply lin3y03_num.both in T. destruct T as (N9 & T2). apply Z.leb_le in N9.
 destruct (two_ok k _ _ U2 k2 K EX EF T2) as (w2 & W).
 pose proof W as (E2 & _ & Ed & _ & Fre & _).
 destruct (third_row k _ U3 _ k3 K EX (lin3w48_c_w12_level.length_at _ _ E2 ltac:(lia)) T3) as (O3 & V3 & N3 & Fr3).
 pose proof (lin3w48_c_w12_level.length_at _ _ V3 N3) as E4.
 destruct (up_list k _ _ K Kb EX (fun j=>get_eq k (scaleT k) (3+z) j) (fill (S z) ((U3-9)/4)%Z us) 0 _ (nextF (twoFront k2 U2) U3 ((U2-9)/4)%Z k3) ltac:(rewrite fill_len;lia) E4 Tu) as (Ou & Ru).
 rewrite fill_len in Ou,Ru.
 exists w2,U2,(twoFront k2 U2),((twoFront k2 U2,3)::List.map (fun g=>(g,3)) (nextF (twoFront k2 U2) U3 ((U2-9)/4)%Z k3::upF (nextF (twoFront k2 U2) U3 ((U2-9)/4)%Z k3) ((U3-9)/4)%Z (fill (S z) ((U3-9)/4)%Z us))).
 split;[exact W|]. split;[split;[exact O3|intros i Hi;exact (Ou i ltac:(lia))]|]. split.
 - intro f. exact (lin3xs6_z_xe2_rows.tail_all k z (f,3) (twoFront k2 U2,3) _ _ w2 K Ed (Fre f) (Fr3 _) Ru).
 - intro g. rewrite lin3i48_level.last_cons. exact (end_ok _ _ _ Te).
Qed.
Theorem uni_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> uniLevelT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold uniLevelT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply lin3y03_num.both in H. destruct H as (H & Rw). apply lin3y03_num.both in H. destruct H as (H & Ro). apply lin3y03_num.both in H. destruct H as (H & St). apply lin3y03_num.both in H. destruct H as (H & Sz). apply lin3y03_num.both in H. destruct H as (R & B).
 unfold uniSizeT in Sz. apply lin3y03_num.both in Sz. destruct Sz as (Sz & A3). apply lin3y03_num.both in Sz. destruct Sz as (Sz & A4). apply lin3y03_num.both in Sz. destruct Sz as (Sz & A5).
 apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (stop_ok k (uS r) (uQ r) K St) as (VQ & SP). destruct (root_ok k (uR r) (uC r) K Ro) as (V & P & RP).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A3;lia).
 pose proof (final_ok k (uC r) ltac:(clear - A3;lia) V) as EF. pose proof (cap_ok z A4) as Zb.
 destruct (uni_rows k z r K Sz ltac:(clear - Sz A4;lia) EF Rw) as (w2 & U2 & f2 & fs & W & Ok & Rows & Fl).
 assert (Rt:lin3e695_law.rootFirst k (rootDate k) \/ lin3e670_initial.rootEmpty k (rootDate k)).
 { unfold uniRootR in B. destruct (uR r);try discriminate B;cbn [rootP] in RP;cbv zeta in RP;[left|left|right];exact RP. }
 assert (Rd:exists M fr qe h mm,lin3xs6_z_xe2_root.readIs n0 M fr qe mm /\ lin3ex4_pass.sizeP (S n0) z M fr qe h /\
   (mm=S (lin3e699_guard.lastTurn k) \/ (mm=S (S (lin3e699_guard.lastTurn k)) /\ 0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lin3e699_guard.lastTurn k))))).
 { assert (Q:(uS r=Wide /\ k mod 4=3) \/ lin3ex4_pass.stopR k (uS r)=true).
   { unfold uniStopR in R. destruct (uS r);try (right;exact R). left. split;[reflexivity|apply Nat.eqb_eq;exact R]. }
   destruct Q as [(Es & K4)|Ro'].
   - rewrite Es in SP. unfold stopP in SP. cbv zeta in SP.
     destruct (lin3xs6_z_xe2_root.wide_read n0 z Sz A5 P Big K4 SP Rt) as (M & fr & qe & h & A & S1).
     exists M,fr,qe,h,(S (S (lin3e699_guard.lastTurn k))). split;[exact A|]. split;[exact S1|]. right. split;[reflexivity|exact (lin3w13_rootg.zero_wide k K P SP)].
   - destruct (lin3xs6_z_ex4_pass.stop_pass n0 z (uS r) Sz A5 P Ro' SP) as (M & fr & qe & h & LP & S1).
     exists M,fr,qe,h,(S (lin3e699_guard.lastTurn k)). split;[left;exact (conj eq_refl (proj1 LP))|]. split;[exact S1|left;reflexivity]. }
 destruct Rd as (M & fr & qe & h & mm & Rd & S1 & Mm).
 destruct Rt as [First|Em].
 - exact (lin3xs6_z_xe2_root.rows_step n0 z Sz A5 Zb src U2 f2 w2 mm _ _ _ M fr qe h fs W Ok (lin3xs6_z_xe2_root.root_first n0 z Sz A5 P Big U2 f2 w2 mm W First Mm) Rd S1 Rows Fl Start Nx).
 - exact (lin3xs6_z_xe2_root.rows_step n0 z Sz A5 Zb src U2 f2 w2 mm _ _ _ M fr qe h fs W Ok (lin3xs6_z_xe2_root.root_void n0 z Sz A5 P Big U2 f2 w2 mm W Em Mm) Rd S1 Rows Fl Start Nx).
Qed.
End WidthS.
