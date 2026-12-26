From L3 Require lin3e20_zone lin3e306_gap lin3e41_tow lin3e42_fast lin3e525_tick lin3e536_block lin3e536_flow lin3e551_read lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e572_nine lin3e626_kind lin3e630_odd lin3e630_seed lin3e640_stop lin3h12_route lin3h50_lift lin3i33_row lin3i41_tenf lin3x17_row lin3x34_c_h50_bridge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h12_route lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e306_gap lin3e20_zone lin3e525_tick lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e570_row lin3e570_slots lin3e570_lift lin3e551_read lin3h50_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation rowRect := lin3x17_row.rowRect.
From L3 Require Import lin3e570_quiet lin3e551_read.
Local Open Scope nat_scope.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation atTen := lin3e640_stop.atTen.
From L3 Require Import lin3i33_row lin3i41_tenf.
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
 { intros i Hi. apply (lin3x34_c_h50_bridge.rect_fund f W x U K R i ltac:(lia)).
   pose proof (Nat.Div0.div_le_mono i 9 2 Hi) as Hd. change (9/2) with 4 in Hd. lia. }
 pose proof (lin3x34_c_h50_bridge.rect_hit f W x U K R 1 ltac:(lia) ltac:(lia)) as Hh. cbv zeta in Hh.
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
