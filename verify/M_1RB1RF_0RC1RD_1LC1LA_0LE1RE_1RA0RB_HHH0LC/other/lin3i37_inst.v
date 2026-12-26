From BusyCoq Require BB62 Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e316_wide lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3e579_speed lin3e695_drop lin3e695_line lin3f27_fold lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h30_ladder lin3h36_four lin3h42_rect lin3h50_bridge lin3h52_chain lin3h52_tower lin3h53_stack lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_row lin3i38_kept lin3i38_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h30_ladder.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation lam3 := lin3e39_inst.lam3.
Local Notation kap3K := lin3e39_inst.kap3K.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Lemma third_ten c : thirdDate (13*4^c-3)=13*4^(S c)-3.
Proof. unfold thirdDate. rewrite Nat.pow_succ_r'. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Section Rows.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Fixpoint rowsTen (i c:nat) : rowsT :=
 match c with 0 => [] | S c' => (dsc i,lin3i27_grow.baseT n d2 dsc i,13*4^c'-3)::rowsTen (S i) c' end.
Lemma moved_ten c : forall i, lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 dsc i c) 10=rowsTen i c.
Proof.
 induction c as [|c IH];intro i;[reflexivity|].
 cbn [lin3i27_grow.rowsUp lin3h53_stack.moved rowsTen]. rewrite (IH (S i)),lin3i27_grow.rows_cnt.
 f_equal. f_equal. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia.
Qed.
End Rows.
Lemma amt_callG ka D : @lin3h52_chain.amtD true ka D=callAmount ka D (@lin3h17_e512_turn.refund true ka (D-2)).
Proof. unfold lin3h52_chain.amtD,callAmount. reflexivity. Qed.
Lemma call_input ka a b c u : 7<=ka<=27 -> RLt ka (4*S (S u)+3) ->
 lin3i36_line.callG (ka-4) u=rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L. assert (El:level (ka-4)=ka) by (unfold level;lia).
 assert (S2:ka+7<=@lin3h16_e511_scale.spanT true 2) by (change (@lin3h16_e511_scale.spanT true 2) with 34;lia).
 unfold lin3i36_line.callG. rewrite El.
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3h22_values.amount_value true ka u ltac:(lia) S2 L) as A.
 pose proof (@lin3h22_values.amount_value true ka 0 ltac:(lia) S2 L0) as A0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;lia|].
 unfold rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.
Lemma lined_d3 ka a b c : 7<=ka -> linedUp (lin3e41_fin.d3K ka a b c).
Proof.
 intro K. destruct (lin3e695_line.second_lined ka K) as (_ & H1 & T & q & Rm & E).
 exact (lin3e695_line.from_params _ _ _ _ T q (lin3e316_wide.wide_middle ka a b c ltac:(lia)) H1 eq_refl eq_refl eq_refl Rm E).
Qed.
Lemma age_big d i u : dh d<=40 -> 100<=u -> S (dh d)<=lin3e579_speed.speed i*(u-u/2).
Proof.
 intros H U. unfold lin3e579_speed.speed. pose proof (Nat.pow_nonzero 2 i ltac:(lia)) as P.
 pose proof (Nat.div_mod u 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M.
 assert (A:50<=u-u/2) by lia. revert A P H. generalize (u-u/2),(2^i),(dh d). intros a p h A P H. nia.
Qed.
Lemma tie_step d r h k q (l':rowsT) qs' P g u W x U K :
 lin3h42_rect.rowRect d W x U K -> x 0=r -> P=dP d -> u=thirdDate h -> (forall i, g i=rowIn d r i) ->
 lin3i37_bridge.tcnt l' qs'=k -> q<=3 -> 8+4*(h+k)+q<=U -> 5+2*(h+k)<=K ->
 lin3i37_bridge.tieOK l' qs' (Pnx (dP d)) (childClock d r) h ->
 lin3i37_bridge.tieOK ((d,r,h)::l') (q::qs') P g u.
Proof.
 intros R E EP Eu Eg Ek Hq HU HK OK. subst r. cbn [lin3i37_bridge.tieOK tl hd]. rewrite Ek.
 split;[exact EP|]. split;[exact Eu|]. split;[exact Eg|]. split;[exact (proj1 (proj2 R))|].
 split;[intros i Hi;apply (lin3h50_bridge.rect_paid d W x U K R i);clear - Hi HU HK;lia|].
 split;[exact Hq|]. split;[|exact OK].
 intros v Hv. unfold thirdDate in Hv. apply (lin3h50_bridge.rect_fund d W x U K R v);[clear - Hv HU Hq;lia|].
 assert (Hv':v<=4*(h+k)+11) by (clear - Hv Hq;lia).
 apply (Nat.le_trans _ ((4*(h+k)+11)/2));[apply Nat.Div0.div_le_mono;exact Hv'|].
 replace (4*(h+k)+11) with (1+(2*(h+k)+5)*2) by (clear;lia). rewrite Nat.div_add by (clear;lia).
 change (1/2) with 0. clear - HK. lia.
Qed.
Local Notation d2 := (lin3e41_fin.d3K (level 9) 21 21 0).
Local Notation ds := (dscG (level 9)).
Local Notation bT := (lin3i27_grow.baseT 9 d2 ds).
Local Notation lowD := (lin3i27_grow.lowD d2 ds).
Local Notation lowR := (lin3i27_grow.lowR 9 d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level 9) 0).
Local Notation h5 := (3*4486).
Local Notation m5 := (4*h5+17).
Local Notation m4 := (4*m5+102).
Local Notation m3 := (4*m4+1458).
Local Notation m2 := (4*m3+(4*4837+4003)).
Definition Hf13 (j:nat) : nat := match j with 0 => m4 | 1 => m5 | 2 => h5 | 3 => 3362 | 4 => 838 | 5 => 207 | _ => 49 end.
Definition qf13 (j:nat) : nat := match j with 0 => 2 | 1 => 3 | 2 => 3 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 2 end.
Lemma tv_rect' d r W x U K l P g m M1 P' g' M :
 lin3h42_rect.rowRect d W x U K -> x 0=r -> P=dP d -> (forall v, v<m -> g v=rowIn d r v) -> thirdDate M1<=m ->
 8+4*M1<=U -> 4+2*M1<=K ->
 towerV l (Pnx (dP d)) (childClock d r) M1 P' g' M -> towerV ((d,r)::l) P g m P' g' M.
Proof. intros R E. subst r. exact (lin3i37_row.tv_rect d W x U K l P g m M1 P' g' M R). Qed.
Local Notation cutFields := lin3i38_kept.cutFields.
Lemma call_amount ka a b c u : 7<=ka<=27 -> RLt ka (4*S (S u)+3) ->
 callAmount ka (2*u+4) (@lin3h17_e512_turn.refund true ka (2*u+4-2))=
 rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L.
 assert (S2:ka+7<=@lin3h16_e511_scale.spanT true 2) by (change (@lin3h16_e511_scale.spanT true 2) with 34;lia).
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3h22_values.amount_value true ka u ltac:(lia) S2 L) as A.
 pose proof (@lin3h22_values.amount_value true ka 0 ltac:(lia) S2 L0) as A0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;lia|].
 unfold rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.
Local Notation rows13 := [(d2,amK);(ds 0,bT 0);(ds 1,bT 1);(ds 2,bT 2)].
Definition ws13 : list lin3f27_fold.rowD :=
 [(d2,amK,thirdDate m3+1,m2,cutFields d2 amK m3 1);
  (ds 0,bT 0,thirdDate m4+2,m3,cutFields (ds 0) (bT 0) m4 2);
  (ds 1,bT 1,thirdDate m5+3,m4,cutFields (ds 1) (bT 1) m5 3);
  (ds 2,bT 2,thirdDate h5+3,m5,cutFields (ds 2) (bT 2) h5 3)].
Definition numbers13 : Prop :=
 (exists W U K, lin3h42_rect.rowRect d2 W (fun u:nat=>@lin3h22_values.amountAt true (level 9) u) U K /\
   8+4*m3+1<=U /\ 5+2*m3<=K) /\
 (forall j, j<=6 -> exists W U K, lin3h42_rect.rowRect (ds j) W (childClock (lowD j) (lowR j)) U K /\
   8+4*Hf13 j+qf13 j<=U /\ 5+2*Hf13 j<=K) /\
 (tollL (dP d2)<=rowPrice d2 amK (thirdDate m3+1))%Z /\
 (forall j, j<=2 -> (tollL (dP (ds j))<=rowPrice (ds j) (bT j) (thirdDate (Hf13 j)+qf13 j))%Z).
Definition start13 (FbN:N) (R:list run) (t:list lev) (c:Q*tape) : Prop :=
 stackV (callV 9 FbN) rows13 R h5 t c.
Definition refusal13 (FbN:N) (R:list run) (t:list lev) (c:Q*tape) : Prop :=
 lin3i38_root.atRefusalK 9 m2 FbN (lin3i38_root.bump ws13)
   (runsZ (lin3i38_kept.topP (Pnx (upperP (level 9))) rows13) t R) c.
