From BusyCoq Require BB62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e257_measured lin3e41_tow lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_pass lin3ex4_root lin3f27_link lin3i22_rear lin3i42_link lin3i48_level lin3r_rules lin3v05_end lin3w11_rows lin3w12_rowg lin3w23_marker lin3w41_band lin3w43_face lin3w48_c_w12_level lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w43_level lin3w48_fast lin3w54_wfast lin3x05_case lin3x05_cross lin3x05_guard lin3x05_pass lin3x05_shape lin3x05_site lin3xd7_root lin3xd9_reg lin3xe0_reg lin3xe2_num lin3xe2_reg lin3xe2_rows lin3xe6_odd lin3xf5_kid lin3xg0_reg lin3xg0_rest lin3xh1_reg lin3xh1_root lin3xi2_face lin3xi2_num lin3xi9_reg lin3xm8_reg lin3xo5_root lin3xp0_reg lin3xp1_reg lin3xp1_stop lin3xp7_gone lin3xs4_more lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_rows lin3xs4_stop lin3xs4_tails lin3y03_gap lin3y04_switch.
From L3 Require lin3xt2_levels lin3xt2_root lin3xt2_even lin3xt2_prod lin3xs4_reg lin3xs4_fast lin3exg_test lin3exg_class lin3exf_root lin3ex7_pow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Lemma mod_nat k C a : Z.of_nat (rootDate k)=C -> (C mod 4=?Z.of_nat a)%Z=true -> rootDate k mod 4=a.
Proof. intros V H. apply Z.eqb_eq in H. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact H. Qed.
(* lin3xt2_reg (part law, stage lin3xt2): THE THIN BRANCH of a regular level (pinch or fold) with a MISSING root at an EVEN date.
   The stop tests, the row two tests and the tail tests are those of lin3xs4_reg; only the root test is new (evenT: root date even, 8 X < contact <= 10.66 X).  The field pR of the table is not read.
   evenOver old: the branch in front of any sound checker of ProdLevel tables. *)
From L3 Require Import lin3xs4_reg.
Local Notation w4 := lin3xt2_levels.w4.
Definition evenT (k:nat) (C:Z) : bool := ((4<=?C)%Z && Z.even C && (@lin3exg_test.dateX w4 k C && (@lin3exg_test.geX w4 k C 1 8 && @lin3exg_test.leX w4 k C 100 1066)))%bool.
Local Open Scope Z_scope.
Theorem even_ok k C : (7<=k)%nat -> evenT k C=true -> Z.of_nat (rootDate k)=C /\ (rootDate k mod 2=0)%nat /\ lin3xt2_even.evenBand k /\ (64<=lin3e83_law.pK k).
Proof.
 intros K H. unfold evenT in H. apply andb_prop in H. destruct H as (H & T). apply andb_prop in H. destruct H as (C4 & Ev). apply Z.leb_le in C4.
 apply andb_prop in T. destruct T as (Dt & T). apply andb_prop in T. destruct T as (A & B).
 pose proof (lin3xt2_levels.date_snd w4 k C K C4 Dt) as W. rewrite Ev in W.
 pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof (lin3exg_class.a_range k (C/2) true K ltac:(lia) W) as (R0 & R).
 apply (lin3exg_test.ge_snd k C K C4) in A;[|lia|lia]. apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia].
 apply (lin3exg_test.strict k (C/2) 1 8 K ltac:(lia) ltac:(lia) ltac:(lia) R) in A.
 pose proof (Z.div_mod C 2 ltac:(lia)) as D2. rewrite Zmod_even,Ev in D2.
 assert (V:Z.of_nat (rootDate k)=C) by (rewrite (lin3exg_class.c_form k (C/2) true K ltac:(lia) W);lia).
 assert (E2:(rootDate k mod 2=0)%nat) by exact (lin3exg_class.c_even k (C/2) true K ltac:(lia) W).
 assert (Ps:0<2^lin3e83_law.pK k) by (apply Z.pow_pos_nonneg;lia).
 assert (NL:lin3exg_class.rootNoLaw k).
 { exists (C/2),true. split;[lia|split;[exact W|]]. unfold lin3exg_class.rgapx. split;lia. }
 split;[exact V|]. split;[exact E2|]. split;[|lia].
 split;[destruct (proj1 (lin3exg_class.nolaw_values k K) NL) as [(_ & X)|(O & _)];[exact X|rewrite E2 in O;discriminate O]|].
 set (T:=1066*4^Z.of_nat (lin3e223_place.upperP k)/100).
 pose proof (Z.div_mod (1066*4^Z.of_nat (lin3e223_place.upperP k)) 100 ltac:(lia)) as D. fold T in D. pose proof (Z.mod_pos_bound (1066*4^Z.of_nat (lin3e223_place.upperP k)) 100 ltac:(lia)) as D1.
 pose proof (proj2 (lin3exg_class.top_edge k (C/2) true K ltac:(lia) W 100 1066 T ltac:(lia) ltac:(lia) ltac:(lia))) as X.
 unfold lin3exg_class.top in X. specialize (X ltac:(lia)).
 change (lin3x05_guard.contact k<=T) in X. lia.
Qed.
Local Open Scope nat_scope.
Definition evenLevelT (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in let U2:=fst (pTwo t) in let kd:=snd (pTwo t) in
 numT k z t &&& (if oneStop n0 (pS t) (pQ t) then true else twoStop n0 (pS t) (pQ t)) &&& evenT k (pC t) &&& secT k X F U2 kd &&& tailT k z X U2 (secF U2 kd) (pRows t).
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3xs4_product.RootOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := lin3xs4_parts.SecondOK.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RestOK := lin3xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
Definition stepS (T:nat->nat->ProdLevel->bool) : Prop := forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> T n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Theorem even_step : stepS evenLevelT.
Proof.
 intros n0 z t src Start Nx H. unfold evenLevelT,numT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Tl). apply both in H. destruct H as (H & Se). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 do 4 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A2. apply Z.leb_le in A,A0,A1. rename A2 into Z1.
 assert (K:7<=k) by (clear - Kz;lia).
 destruct (even_ok k _ K Ro) as (V & Ev & Bd & P64). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A0;lia).
 pose proof (final_ok k (pC t) ltac:(clear - A0;lia) V) as EF.
 assert (Sp:exists mm,StopOK (S n0) z mm /\ rootDate k+3<=lastTurn k).
 { destruct (oneStop n0 (pS t) (pQ t)) eqn:O.
   - destruct (one_stop n0 z Kz Z1 P64 _ _ O) as (VQ & Sk). fold k in VQ,Sk. exists (S (lastTurn k)). split;[apply Sk;[clear - V VQ A;lia|exact Big]|clear - V VQ A;lia].
   - destruct (two_stop n0 z Kz Z1 P64 _ _ St) as (VQ & Sk). fold k in VQ,Sk. destruct (Sk ltac:(clear - V VQ A;lia)) as (Sk1 & _).
     exists (S (S (lastTurn k))). split;[exact Sk1|clear - V VQ A;lia]. }
 destruct Sp as (mm & Sk & Late). pose proof (cap_ok z A1) as Zb.
 destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So). destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2).
 exact (lin3xt2_prod.parts_levelG n0 z mm (lin3xt2_even.evenR k) _ w2 _ _ Kz Z1 Zb Sk (lin3xt2_even.even_walk n0 z mm Kz P64 Big Late Ev Bd)
   (lin3xt2_even.even_law n0 K Ev (proj1 Bd)) S2 (So _) T1 T2 src Start Nx).
Qed.
Definition evenOver (old:nat->nat->ProdLevel->bool) (n0 z:nat) (t:ProdLevel) : bool := if evenLevelT n0 z t then true else old n0 z t.
Theorem even_over old : stepS old -> stepS (evenOver old).
Proof. intros Old n0 z t src Start Nx H. unfold evenOver in H. destruct (evenLevelT n0 z t) eqn:E;[exact (even_step n0 z t src Start Nx E)|exact (Old n0 z t src Start Nx H)]. Qed.
Theorem even_keep old n0 z t : old n0 z t=true -> evenOver old n0 z t=true.
Proof. intro H. unfold evenOver. rewrite H. destruct (evenLevelT n0 z t);reflexivity. Qed.
(* fast copy (lin3xs4_fast, lin3xg8), test by test *)
Definition evenLevelQ (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in let U2:=fst (pTwo t) in let kd:=snd (pTwo t) in
 numT k z t &&& (if lin3xs4_fast.q_xs4_reg_oneStop n0 (pS t) (pQ t) then true else lin3xs4_fast.q_xs4_reg_twoStop n0 (pS t) (pQ t)) &&& evenT k (pC t) &&&
 lin3xs4_fast.q_xs4_reg_secT k X F U2 kd &&& lin3xs4_fast.q_xs4_reg_tailT k z X U2 (secF U2 kd) (pRows t).
Theorem fast_ok n0 z t : evenLevelQ n0 z t=evenLevelT n0 z t.
Proof. unfold evenLevelQ,evenLevelT. cbv zeta. rewrite lin3xs4_fast.q_xs4_reg_oneStop_ok,lin3xs4_fast.q_xs4_reg_twoStop_ok,lin3xs4_fast.q_xs4_reg_secT_ok,lin3xs4_fast.q_xs4_reg_tailT_ok. reflexivity. Qed.
