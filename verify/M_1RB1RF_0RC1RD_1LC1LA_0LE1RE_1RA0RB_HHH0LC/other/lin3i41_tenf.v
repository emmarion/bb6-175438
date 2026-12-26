From BusyCoq Require BB62 Individual62.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e306_gap lin3e41_tow lin3e42_fast lin3e525_tick lin3e536_block lin3e536_flow lin3e551_read lin3e565_seed lin3e570_chain lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e572_nine lin3e626_kind lin3e630_odd lin3e630_seed lin3e640_stop lin3e93_sweep lin3h12_route lin3h17_e512_turn lin3h18_cycle lin3h22_values lin3h42_rect lin3h50_bridge lin3h50_lift lin3h52_chain lin3h53_stack lin3h61_kind lin3h62_rows lin3i25_sizes lin3i27_grow lin3i33_row lin3i33_ten.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3h12_route lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e306_gap lin3e20_zone lin3e223_place lin3h17_e512_turn lin3e525_tick lin3h22_values lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h42_rect lin3e570_row lin3e570_slots lin3e570_lift lin3e570_chain lin3e565_seed lin3e551_read lin3h50_bridge lin3h50_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack lin3i25_sizes.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
From L3 Require Import lin3i27_grow lin3e570_quiet lin3e551_read.
Local Open Scope nat_scope.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Open Scope nat_scope.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation atTen := lin3e640_stop.atTen.
From L3 Require Import lin3i33_row lin3i33_ten.
Local Open Scope nat_scope.
Definition tenFields (f:ldat) (r:Z) : lin3e257_budget.fields :=
 ((7+3)/2,sixGap (dP f),Some (feeAt f r 7),Some (savedAt f r 7 (keptAt f r 3))).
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
 { intros i Hi. apply (lin3h50_bridge.rect_fund f W x U K R i ltac:(lia)).
   pose proof (Nat.Div0.div_le_mono i 9 2 Hi) as Hd. change (9/2) with 4 in Hd. lia. }
 pose proof (lin3h50_bridge.rect_hit f W x U K R 1 ltac:(lia) ltac:(lia)) as Hh. cbv zeta in Hh.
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
Section TenF.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Definition irrTenF (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=13*4^(S m)-3 in let D:=2*S (thirdDate h)+2 in let C2:=rowP C (S (S (S m))) in
 exists sk pk tt rho v z y0 w,
  kindCase kd sk pk tt e1 /\ rho<4 /\ payBand pk (S C2) v /\
  farK n FbN (nextKind sk rho) (nextSize sk pk (S C2) rho) (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y0 /\ stackOver (moved (rU 0 (S m)) 10) y0 w /\
  (atTen (dsc (S m)) (bT (S m)) 3 v w /\ lin3e551_read.visible w=tenFields (dsc (S m)) (bT (S m))) /\ readyK ka D.
Lemma ten_forget FbN m kd e1 c : irrTenF FbN m kd e1 c -> irrTen n d2 dsc FbN m kd e1 c.
Proof.
 intros (sk & pk & tt & rho & v & z & y0 & w & KC & Hr & PB & FK & O & St & (AT & _) & Rd).
 exists sk,pk,tt,rho. exists v,z,y0,w. exact (conj KC (conj Hr (conj PB (conj FK (conj O (conj St (conj AT Rd))))))).
Qed.
End TenF.
