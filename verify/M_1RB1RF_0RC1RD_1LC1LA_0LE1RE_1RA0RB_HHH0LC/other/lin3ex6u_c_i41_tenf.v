From L3 Require lin3e20_zone lin3e226_space lin3e227_upper lin3e233_mark lin3e233_train lin3e242_fall lin3e249_guard lin3e261_birth lin3e279_rows lin3e281_clear lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e525_tick lin3e532_budget lin3e536_block lin3e536_flow lin3e537_cross lin3e551_read lin3e560_gap lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e572_nine lin3e572_start lin3e582_path lin3e583_block lin3e583_four lin3e614_seed lin3e619_place lin3e626_direct lin3e626_kind lin3e630_odd lin3e630_seed lin3e640_stop lin3e93_sweep lin3ex6u_c_h50_bridge lin3h12_route lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h30_ladder lin3h50_lift lin3h52_chain lin3h61_kind lin3h62_rows lin3i33_row lin3i41_tenf lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e532_budget lin3e93_sweep lin3h12_route lin3e560_gap lin3e582_path lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3e42_fast lin3h30_ladder lin3e537_cross lin3e20_zone lin3h17_e512_turn lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e227_upper.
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
From L3 Require Import lin3e583_four lin3e583_block lin3e570_row lin3e570_slots lin3e570_lift lin3e551_read lin3h50_lift.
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
From L3 Require Import lin3e570_quiet lin3e572_start lin3e551_read.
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
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation directGuard := lin3e626_direct.directGuard.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation merged := lin3e614_seed.merged.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Local Notation tollL := lin3e227_upper.tollL.
From L3 Require Import lin3i33_row.
Local Open Scope nat_scope.
Local Notation routePaid := lin3e583_block.routePaid.
From L3 Require Import lin3i41_tenf.
Local Open Scope nat_scope.
Section MergedF.
Variables (f:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : rowRect f W x U K.
Hypothesis HU : 9<=U.
Hypothesis HK : 4<=K.
Local Notation P := (dP f).
Local Notation r := (x 0).
Local Notation g := (rowIn f r).
Theorem ten_blockF (v pk:nat) z (a:bool) (p y:nat) :
 RegA (Pnx P) -> 20<=pk -> pk+6<=S (Pnx P) -> payBand pk (S (Pnx P)) v ->
 emptySlots f r 3 (N.of_nat v) z [] ->
 exists w, routeActionsD P g 3 7 a p y z a p y w /\ atTen f r 3 v w /\
  lin3e551_read.visible w=tenFields f r.
Proof.
 intros RC L20 L6 Pay E.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (Fu:forall i, i<=9 -> rowFund f r i).
 { intros i Hi. apply (lin3ex6u_c_h50_bridge.rect_fund f W x U K R i ltac:(lia)).
   pose proof (Nat.Div0.div_le_mono i 9 2 Hi) as Hd. change (9/2) with 4 in Hd. lia. }
 pose proof (lin3ex6u_c_h50_bridge.rect_hit f W x U K R 1 ltac:(lia) ltac:(lia)) as Hh. cbv zeta in Hh.
 change (2*1+1+3) with 6 in Hh. change (2*1+1) with 3 in Hh.
 assert (FF:lin3e630_seed.fourFund f r 3).
 { split;[intros i Hi;apply Fu;lia|exact (proj1 Hh)]. }
 destruct (lin3e630_seed.payment_gate f r 3 v pk HR L20 L6 Pay FF) as [G N1].
 set (u:=sentAt f r 3 (N.of_nat v)) in *.
 destruct (action_still _ _ _ _ _ _ _ _ (lin3e572_nine.new_single P p u HR N1) eq_refl) as (Ri & _).
 destruct (odd_fourD f r 3 _ z a p y [] a p y _ HR eq_refl G E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))) as (w1 & A1 & (P7 & V7 & T7)).
 destruct (row_three f r 7 _ w1 a p (fun i Hi=>Fu i ltac:(lia)) P7 V7) as (w & A2 & P10 & T10 & V10).
 rewrite (lin3e630_odd.odd_slots f r 7 _ eq_refl) in V10.
 exists w. split;[|split].
 - exact (lin3h12_route.actions_joinD _ _ 4 3 3 _ _ _ _ _ _ _ _ _ _ _ _ A1 (proj2 (rows_still _ _ _ _ _ _ _ _ _ y A2))).
 - unfold atTen. cbv zeta. fold u.
   split;[exact P10|]. split;[rewrite V10;reflexivity|]. split;[rewrite T10;exact T7|].
   split;[exact N1|]. split.
   + unfold lin3e306_gap.short_gap,narrowSeed in *. lia.
   + intros x0 t0. exact (lin3e536_block.no_upper_merge (Pnx P) u x0 t0 RC N1).
 - exact V10.
Qed.
End MergedF.
