From L3 Require lin3e272_lift lin3e40_w4 lin3e415_floor lin3h34_lifts.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e39_inst lin3e271_full lin3e20_zone lin3e237_amount lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h20_admt lin3h22_values lin3e549_weight lin3e41_fin lin3e538_tests lin3e236_deposit lin3e302_pure lin3e38_lvl lin3e42_fast lin3e252_amount lin3h32_line lin3e229_hit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e580_sound lin3e267_law lin3e270_range lin3h41_mass lin3h42_rect lin3h42_mass lin3h36_four lin3e549_weight lin3h43_window.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Lemma cf_up l U k : 4<=l -> (S k<=U)%nat -> cfL l U k<=cfL l U (S k).
Proof.
 intros L H. destruct U as [|u];[lia|]. rewrite (cf_mu l u k),(cf_lam l u k) by lia.
 pose proof (cf_pos l u k L). unfold muL. nia.
Qed.
Lemma cf_rect l u k U K : 4<=l -> (k<=u)%nat -> (u<=U)%nat -> (k<=K)%nat -> (K<=U)%nat -> cfL l u k<=cfL l U K.
Proof.
 intros L H1 H2 H3 H4. apply (Z.le_trans _ (cfL l U k));[apply cf_order;[exact L|lia|lia]|].
 replace K with (k+(K-k))%nat by lia. assert (H5:(k+(K-k)<=U)%nat) by lia. revert H5. generalize (K-k)%nat. intro d.
 induction d as [|d IH];intro H5.
 - replace (k+0)%nat with k by lia. lia.
 - apply (Z.le_trans _ _ _ (IH ltac:(lia))). replace (k+S d)%nat with (S (k+d)) by lia. apply cf_up;[exact L|lia].
Qed.
Lemma third_okL ka w c c1 v v0 U' : (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 c1<=c -> c<=wt U' -> (lam2^2 | c) ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seed ka)) ->
 vL (lamT 2) (kapT ka 2) v0=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c1*seed ka)) ->
 lin3e40_w4.lo4K ka<=v0 ->
 okG (e4 ka w) v.
Proof.
 intros K HU HU9 C01 CU Dv M M0 Lo. assert (K3:(3<=ka)%nat) by lia.
 pose proof (fourth_class ka c v K Dv M) as R.
 destruct (top_massL ka U' K HU HU9) as (MX & BX & _). cbv zeta in MX,BX.
 pose proof (unit_sign ka K) as Sg. pose proof lam4_low as L4.
 assert (B:lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka).
 { revert M M0 MX Sg. generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s M M0 MX Sg.
   assert (A0:v0<=v).
   { apply (vL_le (lamT 2) (kapT ka 2) v0 v c1 c (f1*(f2*s)) ltac:(lia) Sg);[rewrite M0;ring|rewrite M;ring|exact C01]. }
   assert (A1:v<=budget4 ka (budget3 ka (@core0 true ka U'))).
   { apply (vL_le (lamT 2) (kapT ka 2) _ _ c (wt U') (f1*(f2*s)) ltac:(lia) Sg);[rewrite M;ring|rewrite MX;ring|exact CU]. }
   lia. }
 pose proof (lin3e40_w4.lvg4_K ka K3) as L.
 assert (P4:(4<=PL ka 3)%nat) by (change (PL ka 3) with (Pnx (front3 ka));unfold Pnx;lia).
 pose proof (next_tests _ _ _ _ _ _ _ _ v P4 L B R) as [_ MT].
 split;[exact B|]. split;[|exact MT].
 destruct L as (_ & _ & _ & _ & Land & _). exact (Land _ R B).
Qed.
Theorem three_rect ka w c0 x U3 K3 U' : (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 0<c0 -> (lam2^2 | c0) -> (K3<=U3)%nat -> cfL (lamT 2) U3 K3*c0<=wt U' ->
 (forall u, (u<=U3)%nat ->
   vL (lamT 2) (kapT ka 2) (x u)=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(lamT 2^Z.of_nat u*c0*seed ka))) ->
 lin3e40_w4.lo4K ka<=x 0%nat ->
 rowRect (e4 ka w) (W4 ka c0) x U3 K3.
Proof.
 intros K HU HU9 Lf C0 D0 HK Top Hx Lo. assert (K3':(3<=ka)%nat) by lia. pose proof lam4_low as L4.
 assert (P4:(4<=PL ka 3)%nat) by (change (PL ka 3) with (Pnx (front3 ka));unfold Pnx;lia).
 assert (Ms:forall c v, massG (e4 ka w) (W4 ka c0) c v ->
   vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*c0*seed ka))).
 { intros c v M. unfold massG,W4 in M. cbn [dlam dkap e4 d4K] in M. rewrite M. apply alg4. }
 split;[exact (lin3e40_w4.lvg4_K ka K3')|]. split;[exact (regA_PL ka 3 K3')|]. split;[exact P4|]. split;[exact L4|].
 split.
 { unfold W4. pose proof (unit_sign ka K) as Sg. revert Sg.
   generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
   replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
 split.
 { intros u Hu. unfold massG,W4. cbn [dlam dkap e4 d4K]. rewrite (Hx u Hu). symmetry. apply alg4. }
 split.
 { intros u k v Hk Hu Hkk M. apply Ms in M. cbn [dlam e4 d4K] in M.
   pose proof (Hx 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r in M0.
   pose proof (cf_pos (lamT 2) u k L4) as Cp. pose proof (cf_rect (lamT 2) u k U3 K3 L4 Hk Hu Hkk HK) as Ch.
   apply (third_okL ka w (cfL (lamT 2) u k*c0) (1*c0) v (x 0%nat) U' K HU HU9);[nia| |exact (Z.divide_mul_r _ _ _ D0)|exact M|exact M0|exact Lo].
   apply (Z.le_trans _ (cfL (lamT 2) U3 K3*c0));[|exact Top].
   apply Z.mul_le_mono_nonneg_r;[lia|exact Ch]. }
 intros u1 k1 u2 k2 b c d Mb Mc Y0.
 apply Ms in Mb. apply Ms in Mc. cbn [dlam e4 d4K] in Mb,Mc.
 pose proof (fourth_class ka _ b K (Z.divide_mul_r _ _ _ D0) Mb) as Rb.
 pose proof (fourth_class ka _ c K (Z.divide_mul_r _ _ _ D0) Mc) as Rc.
 cbn [dP dkc djc dkk e4 d4K] in Y0 |- *.
 rewrite c4h_eq in Rb,Rc.
 pose proof (lin3h34_lifts.frozen_hit ka w b c d K3' Lf Rb Rc) as G. cbv zeta in G.
 change (lin3e270_range.sizeAt ka 1) with (PL ka 3) in G.
 rewrite (hit_closed (PL ka 3) b c d (proj1 (regA_PL ka 3 K3'))) in G.
 unfold lin3e272_lift.contactWidth in G. rewrite (lin3e271_full.front_eq ka) in G.
 exists (ka+9)%nat,(S (ka+9)),w. unfold allGate. rewrite (G Y0). reflexivity.
Qed.
Lemma born_floor e W x U K u rs G :
 let P:=dP e in
 rowRect e W x U K -> 0<=dkap e -> 1<=dlo e ->
 ladderG e W u 0 rs -> (1<=length rs<=S u)%nat -> (u+8<=U)%nat -> (length rs+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 4^Z.of_nat P<=xinR e x u rs G 0.
Proof.
 intros P RG Y2 Lo1 L Hn HU HK Ri G0.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 assert (Nr:rs<>[]) by (intro Z0;rewrite Z0 in Hn;cbn in Hn;lia).
 pose proof (ladder_lastG e W H4 u rs 0 Nr L) as Mx. change (0+length rs-1)%nat with (length rs-1)%nat in Mx.
 set (xc:=last rs 0) in *.
 destruct (Htest u (length rs-1)%nat xc ltac:(lia) ltac:(lia) ltac:(lia) Mx) as ((Lox & _) & _).
 assert (X1:1<=xc) by lia.
 unfold massG in Mx.
 pose proof (massQ e W x U K RG 0 u rs G L Hn ltac:(lia) ltac:(lia) Ri G0) as M0.
 change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. unfold upMass in M0.
 apply (lin3e415_floor.link_floor P (dlam e) (dkap e) xc _ HA ltac:(lia));[unfold vL;nia|unfold vL;nia|].
 rewrite Mx. exact M0.
Qed.
