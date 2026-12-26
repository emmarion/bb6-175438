From L3 Require lin3e20_zone lin3e226_space lin3e233_mark lin3e233_train lin3e242_fall lin3e249_guard lin3e279_rows lin3e281_clear lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e520_gaps lin3e521_scale lin3e532_budget lin3e536_flow lin3e537_cross lin3e560_gap lin3e570_lift lin3e570_row lin3e572_start lin3e582_path lin3e583_four lin3e93_sweep lin3ex6u_c_h50_bridge lin3h12_route lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h30_ladder lin3h52_chain lin3h52_tower lin3h61_kind lin3h62_rows lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e532_budget lin3e93_sweep lin3h12_route lin3e560_gap lin3e582_path lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3h30_ladder lin3e537_cross lin3e20_zone lin3h17_e512_turn lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_four lin3e570_row lin3e570_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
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
From L3 Require Import lin3e572_start.
Local Open Scope nat_scope.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales5 := lin3e249_guard.scales5.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Open Scope nat_scope.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Lemma two_amount ka (d2:ldat) W U K u : rowRect d2 W (amF ka) U K -> u<=U ->
 rowIn d2 (amK ka) u=@lin3h52_chain.amtD true ka (2*S u+2).
Proof.
 intros R H. rewrite lin3h52_tower.amt_call. symmetry.
 exact (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R u H).
Qed.
