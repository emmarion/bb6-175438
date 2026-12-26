From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e233_train lin3e242_fall lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e532_budget lin3e536_flow lin3e537_cross lin3e560_gap lin3e570_ready lin3e570_row lin3e572_start lin3e583_block lin3e583_four lin3ex6u_c_h50_bridge lin3h12_route lin3h17_e512_turn lin3h18_cycle lin3h22_values lin3h30_ladder lin3h52_chain lin3i25_sizes lin3i27_grow lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3h12_route lin3e560_gap lin3e233_train lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3e42_fast lin3h30_ladder lin3e537_cross lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e42_fast.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_four lin3e583_block lin3e570_row lin3e570_ready.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3i25_sizes.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i27_grow.
Section Tower.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation baseT := (lin3i27_grow.baseT n d2 dsc).
Local Notation baseT_low := (lin3i27_grow.baseT_low n d2 dsc).
Local Notation lowD := (lin3i27_grow.lowD d2 dsc).
Local Notation lowR := (lin3i27_grow.lowR n d2 dsc).
Definition towerOK (m:nat) : Prop :=
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\ RegA (dP (dsc i)) /\
    (forall j, j<=3*4^c-3 -> routePaid (dsc i) (baseT i) j) /\
    (forall u, u<=3*4^(S c)-3 -> rowIn (dsc i) (baseT i) u=childClock (lowD i) (lowR i) u)) /\
 loneAdmission (dsc m) (baseT m) /\ initialBill (dsc m) (baseT m).
Theorem tower_rects (m:nat) (Wt:nat->Z) (Ut Kt:nat->nat) :
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\
    rowRect (dsc i) (Wt i) (childClock (lowD i) (lowR i)) (Ut i) (Kt i) /\
    12*4^c<=Ut i /\ 6*4^c<=Kt i) ->
 towerOK m.
Proof.
 intro H. split.
 - intros i c E. destruct (H i c E) as (EP & R & HU & HK). pose proof (pow4_pos c) as Pc.
   rewrite (baseT_low i). split;[exact EP|]. split;[exact (proj1 (proj2 R))|]. split.
   + intros j Hj. exact (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ _ R j ltac:(lia) ltac:(lia)).
   + intros u Hu. symmetry. apply (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R u).
     rewrite (Nat.pow_succ_r' 4 c) in Hu. lia.
 - destruct (H m 0 ltac:(lia)) as (_ & R & HU & HK). change (4^0) with 1 in HU,HK. rewrite (baseT_low m). split.
   + exact (lin3ex6u_c_h50_bridge.rect_lone _ _ _ _ _ R).
   + exact (lin3ex6u_c_h50_bridge.rect_bill _ _ _ _ _ R ltac:(lia) ltac:(lia)).
Qed.
End Tower.
