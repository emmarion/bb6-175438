From L3 Require lin3e227_upper lin3e229_hit lin3e271_full lin3e288_class lin3e318_three lin3e573_order lin3e579_class lin3e579_speed lin3e580_sound lin3e772_index lin3e774_residue lin3g01_slot lin3h42_rect lin3h50_bridge lin3h78_wide lin3i37_row lin3i38_kept lin3w09_cut lin3w09_lean.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e565_seed lin3e566_core lin3e570_ready lin3e570_row.
Import ListNotations.
From L3 Require Import lin3e695_drop lin3e695_turn lin3e570_block lin3e570_slots lin3e582_route lin3e774_inside lin3e38_sz.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rapid := lin3e318_three.rapid.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation leanRoute := lin3w09_lean.leanRoute.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation X4 P := (4^Z.of_nat P)%Z.
Lemma four_big n : 10<=n -> (100*Z.of_nat n<=X4 n)%Z.
Proof.
 intro H. induction H as [|n H IH];[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem rect_lean d W x U K h i :
 lin3h42_rect.rowRect d W x U K -> 7+4*h<=U -> 3+2*h<=K ->
 dlam d=lamT i -> rapid d -> linedUp d -> lin3e579_class.compatible d ->
 S (dh d)<=lin3e579_speed.speed i*((8+4*h)-(8+4*h)/2) -> (rowPrice d (x 0%nat) (8+4*h)<=X4 (dP d))%Z ->
 leanRoute d (x 0%nat) h.
Proof.
 intros R HU HK L Ra Li Co Age Hi.
 pose proof (lin3i37_row.rect_viable d W x U K R) as V.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz. pose proof (proj1 (proj2 (proj2 V))) as Cap.
 pose proof (lin3i37_row.marked_age d (x 0%nat) _ i D Co L Age) as M.
 pose proof (lin3i37_row.durable_marked d (x 0%nat) _ D (proj1 Li) M) as Du.
 assert (Fu:forall v,v<=7+4*h -> rowFund d (x 0%nat) v).
 { intros v Hv. apply (lin3h50_bridge.rect_fund d W x U K R v);[lia|].
   apply (Nat.le_trans _ ((7+4*h)/2));[apply Nat.Div0.div_le_mono;exact Hv|].
   replace (7+4*h) with (1+(2*h+3)*2) by (clear;lia). rewrite Nat.div_add by (clear;lia). change (1/2) with 0. clear - HK. lia. }
 pose proof (Fu (6+4*h) ltac:(lia)) as Fb. pose proof (Fu (7+4*h) ltac:(lia)) as Fc.
 pose proof (price_bounds _ _ _ Fb) as [B0 B1]. pose proof (price_bounds _ _ _ Fc) as [C0 C1].
 pose proof (lin3e288_class.max_width d D) as Wd.
 assert (Eu:localDate h+3=8+4*h) by (unfold localDate;lia).
 assert (E1:S (localDate h)=6+4*h) by (unfold localDate;lia).
 assert (E2:S (S (localDate h))=7+4*h) by (unfold localDate;lia).
 pose proof (lin3e573_order.row_order d (x 0%nat) (6+4*h) (8+4*h) D Cap ltac:(lia)) as Ord.
 assert (F4:(0<X4 (dP d))%Z) by (apply Z.pow_pos_nonneg;lia).
 pose proof (lin3h50_bridge.price_mass d W x U K R (6+4*h)) as Mb. pose proof (lin3h50_bridge.price_mass d W x U K R (7+4*h)) as Mc.
 pose proof (lin3e38_sz.L_A (dP d) Sz) as PL. pose proof (four_big (dP d) (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 10 976) eq_refl) (proj1 Sz))) as LL. pose proof (proj1 Sz) as P9.
 pose proof (lin3h78_wide.toll_form (dP d) Sz) as TF.
 unfold lin3w09_lean.leanRoute. cbv zeta. rewrite Eu.
 split;[intros v Hv;apply Fu;unfold localDate in Hv;lia|].
 split;[exact V|]. split;[exact Ra|]. split;[exact Du|]. split;[exact M|].
 split.
 { unfold trainPrice. cbv zeta. unfold lin3e774_residue.middle,lin3e772_index.chargeAt,lin3e774_residue.scale.
   split;[lia|]. split;[lia|]. intros [Bad _]. exfalso. lia. }
 split;[lia|].
 unfold feeAt. rewrite E2,E1. unfold route.
 rewrite (lin3e271_full.train_price d _ _ D B0 C0),(lin3e229_hit.hit_closed _ _ _ _ Sz).
 destruct (lin3g01_slot.hit_window (dP d) (rowPrice d (x 0%nat) (6+4*h)) (rowPrice d (x 0%nat) (7+4*h)) (rowPrice d (x 0%nat) (8+4*h)) Sz
   B0 ltac:(lia) C0 ltac:(lia) Ord ltac:(lia)) as [Y0 Y1].
 cbv zeta. split;[exact Y0|]. split;[exact Y1|].
 destruct R as (_ & _ & _ & _ & _ & _ & _ & Cert).
 destruct (Cert _ _ _ _ _ _ _ Mb Mc Y0) as (a & j & t & Wn).
 intros q rho g Eq Two Rho G Psi. exact (lin3e580_sound.all_sound q _ rho g _ a j t Eq Two Rho G Psi Y0 Y1 Wn).
Qed.
Lemma ck_paidL P g d r W x U K l h h1 m mA i q ws :
 lin3h42_rect.rowRect d W x U K -> x 0%nat=r -> P=dP d -> (forall v, v<mA -> g v=rowIn d r v) ->
 cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
 q<=3 -> 8+4*h1+q<=U -> 5+2*h1<=K ->
 dlam d=lamT i -> rapid d -> linedUp d -> lin3e579_class.compatible d ->
 S (dh d)<=lin3e579_speed.speed i*((thirdDate h1+q)-(thirdDate h1+q)/2) -> (tollL (dP d)<=rowPrice d r (thirdDate h1+q))%Z ->
 thirdDate h1+q<m -> m<=mA ->
 cutsL P g ((d,r)::l) h m mA ((d,r,thirdDate h1+q,m,lin3i38_kept.cutFields d r h1 q)::ws).
Proof.
 intros R E EP Eg C Hq HU HK L Ra Li Co Age T Hu Hm. subst r.
 pose proof (lin3i37_row.rect_viable d W x U K R) as V.
 pose proof (lin3i37_row.marked_age d (x 0%nat) _ i (proj1 V) Co L Age) as M.
 destruct (lin3i37_row.turn_atoms d (x 0%nat) _ i V Ra L Li M T) as (F & Fo & Du & _).
 apply (lin3w09_cut.cl_cons P g d (x 0%nat) l h h1 m mA i q ws EP Eg (proj1 (proj2 R)));
  [|exact C|exact Hq| |exact V|exact L|exact Ra|exact Li|exact Du|exact Hu|exact Hm|exact F|exact Fo|exact M].
 - apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3h50_bridge.rect_paid d W x U K R j);clear - Hj HU HK;lia.
 - intros v Hv. apply (lin3h50_bridge.rect_fund d W x U K R v);[unfold thirdDate in Hv;clear - Hv HU Hq;lia|].
   unfold thirdDate in Hv. assert (Hv':v<=4*h1+11) by (clear - Hv Hq;lia).
   apply (Nat.le_trans _ ((4*h1+11)/2));[apply Nat.Div0.div_le_mono;exact Hv'|].
   replace (4*h1+11) with (1+(2*h1+5)*2) by (clear;lia). rewrite Nat.div_add by (clear;lia).
   change (1/2) with 0. clear - HK. lia.
Qed.
Lemma ck_lean P g d r W x U K l h h0 m mA i ws :
 let h1:=S h0 in
 lin3h42_rect.rowRect d W x U K -> x 0%nat=r -> P=dP d -> (forall v, v<mA -> g v=rowIn d r v) ->
 cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
 7+4*h1<=U -> 3+2*h1<=K ->
 dlam d=lamT i -> rapid d -> linedUp d -> lin3e579_class.compatible d ->
 S (dh d)<=lin3e579_speed.speed i*((8+4*h1)-(8+4*h1)/2) ->
 (rowPrice d r (8+4*h1)<=X4 (dP d))%Z -> (tollL (dP d)<=rowPrice d r (thirdDate h1))%Z ->
 thirdDate h1<m -> m<=mA ->
 cutsL P g ((d,r)::l) h m mA ((d,r,thirdDate h1+0,m,lin3i38_kept.cutFields d r h1 0)::ws).
Proof.
 intros h1 R E EP Eg C HU HK L Ra Li Co Age Low T Hu Hm. subst r.
 pose proof (rect_lean d W x U K h1 i R HU HK L Ra Li Co Age Low) as Lean.
 pose proof (lin3i37_row.rect_viable d W x U K R) as V.
 assert (Ed:thirdDate h1+0=thirdDate h1) by (clear;lia).
 assert (M:markedFrom d (x 0%nat) (thirdDate h1+0)).
 { destruct Lean as (_ & _ & _ & _ & Mk & _). intros v j Hv Hj. apply Mk;[unfold thirdDate in Hv;unfold localDate;clear - Hv;lia|].
   rewrite Ed in Hj. replace (localDate h1+3) with (0+(2*h1+4)*2) by (unfold localDate;clear;lia). rewrite Nat.div_add by (clear;lia).
   unfold thirdDate in Hj. replace (9+4*h1) with (1+(2*h1+4)*2) in Hj by (clear;lia). rewrite Nat.div_add in Hj by (clear;lia).
   exact Hj. }
 rewrite <-Ed in T,Hu.
 destruct (lin3i37_row.turn_atoms d (x 0%nat) _ i V Ra L Li M T) as (F & Fo & Du & _).
 apply (lin3w09_cut.cl_cons P g d (x 0%nat) l h h1 m mA i 0 ws EP Eg (proj1 (proj2 R)));
  [|exact C|clear;lia| |exact V|exact L|exact Ra|exact Li|exact Du|exact Hu|exact Hm|exact F|exact Fo|exact M].
 - split;[|right;exact Lean]. intros j Hj. apply (lin3h50_bridge.rect_paid d W x U K R j);unfold h1 in *;clear - Hj HU HK;lia.
 - intros v Hv. exfalso. clear - Hv. lia.
Qed.
