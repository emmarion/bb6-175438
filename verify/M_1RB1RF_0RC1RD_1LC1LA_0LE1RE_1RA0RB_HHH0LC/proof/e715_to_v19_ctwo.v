(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e101_to_e121_lev e103_to_xv8_ftr e105_to_e707_train e110_to_h08_path e115_to_e362_gate
 e123_to_e707_start e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e227_to_e335_child e229_to_e549_four
 e232_to_e493_land e239_to_e506_start e246_to_h10_exit e259_to_i38_budget e309_factors_to_numbers e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack
 e33_to_e115_p10 e343_to_e695_law e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e544_to_h24_row e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e708_to_x04_series
 e714_to_x04_gap e74_to_e196_spill e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range f11_to_f80_f12_child
 f14_to_v07_marg f15_to_w59_price f17_to_h93_rows.
From L3 Require lin3e718_law lin3i05_series.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e715_top.
Import lin3e309_rate lin3e83_law lin3e134_tok lin3e38_sz lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard lin3e92_inv lin3e227_relay
 lin3e309_factors lin3e547_product lin3e525_plan.
Local Open Scope Z_scope.
Local Opaque lin3e35_kap.P0K.
Lemma ceiling_magnification a s : 1000000<=a ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 267911425*(267911425+255*267911425*s)<=2^110*a^3.
Proof.
 intros A ->. assert (H:a*a<=a*a*a) by nia. nia.
Qed.
Lemma ceiling_token x : 1024<=x ->
 17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1)<=3*2^16*x^3.
Proof. intro H. assert (D:x*x<=x*x*x) by nia. nia. Qed.
Lemma ceiling_cubic ka : (3<=ka)%nat ->
 17*(5*Bq ka-1)<=3*2^16*base_power ka^3.
Proof.
 intro K. unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK ka) by (unfold pK;lia).
 rewrite !Z.pow_add_r by lia.
 rewrite (Z.mul_comm 3 (pK ka)), (Z.mul_comm 2 (pK ka)), !Z.pow_mul_r by lia.
 replace (2^pK ka*2^2) with (4*2^pK ka) by ring.
 replace ((2^pK ka)^2*2^5) with (32*(2^pK ka)^2) by ring.
 replace ((2^pK ka)^3*2^7) with (128*(2^pK ka)^3) by ring.
 apply ceiling_token. exact (proj1 (lin3e134_tok.A_big ka K)).
Qed.
Lemma ceiling_normal x a Y M T : 1024<=x -> a=16*x^4 -> 0<Y ->
 0<=M<=2^110*a^3 -> 0<=T<=3*2^16*x^3 ->
 M*T*Y*x<=3*2^106*Y*(65536*a^4).
Proof.
 intros B A P [M0 M1] [T0 T1].
 transitivity (2^110*a^3*(3*2^16*x^3)*Y*x).
 - apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_r;[lia|].
   apply Z.mul_le_mono_nonneg;lia.
 - rewrite A. apply Z.eq_le_incl. ring.
Qed.
Lemma start_ceiling ka : (6<=ka)%nat ->
 startMass ka*base_power ka<=3*2^106*Yq ka 20 5*root_power ka.
Proof.
 intro H. assert (K:(3<=ka)%nat) by lia.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 unfold startMass,root_power. rewrite amount_at. unfold balanceAt. change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
 rewrite factor_balance,(vv_tok ka K 20 5 ltac:(lia) F),raised_power.
 replace (magnify ka*(17*Yq ka 20 5*(5*Bq ka-1)))
  with (magnify ka*(17*(5*Bq ka-1))*Yq ka 20 5) by ring.
 apply ceiling_normal.
 - exact (proj1 (lin3e134_tok.A_big ka K)).
 - apply base_four.
 - apply lin3e92_inv.Yq_pos;auto;lia.
 - unfold magnify,upperSlope. rewrite (FF_A ka K).
   pose proof (lin3e38_sz.A_big _ (lin3e38_sz.regP ka K)) as H0.
   split;[|apply ceiling_magnification;auto].
   refine (Z.le_trans _ _ _ _ (proj1 (magnification _ _ H0 eq_refl))).
   apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - split;[|exact (ceiling_cubic _ K)].
   refine (Z.le_trans _ _ _ _ (proj1 (cubic_factor _ K))).
   apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold base_power;pose proof (proj1 (lin3e134_tok.A_big ka K));lia].
Qed.
End lin3e715_top.

Module lin3e719_rewind.
Import Individual62 lin3r_rules lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_train lin3e718_object
 lin3e716_iter lin3e718_law lin3e718_paid.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lin3e27_geo.lam2.
Definition sweepable k u m t :=
 let d:=lowD k 3 in let r:=due k 0 in
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ h+2<=z /\ canKeep d r v z /\ validMarks k v z.
End lin3e719_rewind.

Module lin3f18_marker.
Import lin3e318_three lin3e697_mass lin3e659_bound lin3e653_find lin3e664_prefix lin3e699_pin lin3e715_top lin3e27_geo lin3e38_k2 lin3e41_tow
 lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin
 lin3e9_unit lin3e715_compare lin3e787_stop lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law.
Local Open Scope Z_scope.
Local Transparent base_power pK root_power.
Lemma four_cap X Y R t V :
 0<X -> 0<R -> 0<t ->
 5*256*1021*(Y*(lam2*t))<X ->
 V*X<=3*2^106*Y*R -> t*V<=3*10^15*R.
Proof.
 intros P Q T A B. unfold lam2 in *.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
 rewrite <- (Z.mul_assoc t).
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ T) B) _).
 replace (t*(3*2^106*Y*R)) with ((3*2^106*(Y*t))*R) by ring.
 replace (3*10^15*R*X) with (3*10^15*X*R) by ring.
 apply Z.mul_le_mono_nonneg_r;[lia|]. nia.
Qed.
Lemma four_lower k q :
 chooseStop k q=CrossFour -> 5*256*1021*measured k q<2^pK k.
Proof.
 unfold chooseStop. cbv zeta.
 repeat match goal with |- context[if ?b then _ else _] => destruct b eqn:? end;
  try discriminate. intros _.
 match goal with H:(_ <=? 5*256*1021*_)=false |- _ => apply Z.leb_gt in H;exact H end.
Qed.
Theorem four_band k q :
 (7<=k)%nat -> chooseStop k q=CrossFour ->
 lam2^Z.of_nat (S q)*startMass k<=3*10^15*root_power k.
Proof.
 intros K H. apply four_lower in H.
 assert (P:0<base_power k) by (unfold base_power,pK;apply Z.pow_pos_nonneg;lia).
 assert (Q:0<root_power k) by (unfold root_power;apply Z.pow_pos_nonneg;lia).
 assert (T:0<lam2^Z.of_nat (S q)) by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold measured in H.
 replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) in H by lia.
 rewrite Z.pow_succ_r in H by lia.
 exact (four_cap _ _ _ _ _ P Q T H (start_ceiling k ltac:(lia))).
Qed.
Theorem four_bracket k q :
 (7<=k)%nat -> chooseStop k q=CrossFour ->
 gainAt lam2 q 0*startMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intros K H. pose proof (four_band k q K H) as B. pose proof (limit_floor k (PeanoNat.Nat.lt_le_incl _ _ K)) as D.
 assert (R:0<=root_power k) by (unfold root_power;apply Z.pow_nonneg;lia).
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia.
 rewrite <-Z.mul_assoc in B.
 generalize dependent (lam2^Z.of_nat q*startMass k). intros x B.
 generalize dependent (vL lam2 (kap2K k) (AP (upperP k))). intros y D.
 generalize dependent (root_power k). intros w R B D.
 unfold lam2 in *. lia.
Qed.
Local Open Scope nat_scope.
Lemma zero_under d r q :
 viable d r -> rapid d -> 2<=q ->
 (gainAt (dlam d) q 0*capital d r<=capital d (AP (dP d)))%Z ->
 0<wideMarker d r q.
Proof.
 intros V A Q B. destruct V as (D & _ & X & _).
 rewrite <-mass_mark in B by (exact D||lia).
 assert (M:(valueAt d r q 0<=AP (dP d))%Z).
 { destruct A as (L & _). unfold capital,vL in B. nia. }
 destruct (boundary_spec (fun i=>(valueAt d r q i<=?AP (dP d))%Z) (q/2)) as (_ & J & _).
 fold (wideMarker d r q) in J.
 assert (1<=q/2) by (apply Nat.div_le_lower_bound;lia).
 destruct (wideMarker d r q) as [|w] eqn:W;[|lia].
 destruct J as [J|J];[lia|]. apply Z.leb_gt in J. lia.
Qed.
Theorem last_marker k q :
 let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lastTurn k=q -> chooseStop k q=CrossFour -> 0<wideMarker d r q.
Proof.
 intros d r K E H.
 pose proof (proj1 (turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) as T. rewrite E in T.
 pose proof (room_past k _ (PeanoNat.Nat.lt_le_incl _ _ K) (root_date k (PeanoNat.Nat.lt_le_incl _ _ K))) as Rm.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 pose proof (four_bracket k q K H) as B. rewrite initial_eq in B.
 exact (zero_under d r q V A ltac:(lia) B).
Qed.
End lin3f18_marker.

Module lin3f18_sweep.
Import Arith List ZArith NArith Lia lin3e9_unit lin3e35_kap lin3e38_lvl lin3e27_geo lin3e555_order lin3e546_gate lin3e504_update lin3e718_law
 lin3e718_paid lin3e11_inv lin3e717_cap Individual62 ES_v3 lin3e20_zone lin3e41_tow lin3e227_upper lin3e318_three lin3e530_ledger lin3e573_order
 lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_prefix lin3e675_zero lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index
 lin3e504_hist lin3e669_origin lin3e669_align lin3e695_law lin3e695_low lin3e696_return lin3e716_seed lin3e696_law lin3e696_last lin3e670_initial
 lin3e715_saved lin3e719_rewind lin3e719_init lin3e787_seed lin3e787_stop lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e717_digits
 lin3e697_bridge lin3e696_rise lin3e663_rate lin3e720_land lin3e653_find lin3f16_older lin3f18_marker ListNotations.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker lastTurn.
Lemma marks_from k v m :
 let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> m<=v -> (forall i,i<m -> (valueAt d r v i<=AP (upperP k))%Z) ->
 validMarks k (S v) m.
Proof.
 intros d r K M H.
 unfold validMarks,passGaps,gapsOf,saved,ledger,tagged. fold d r.
 replace (S v-1) with v by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r v i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - split;[exact (floor_root k v i K ltac:(lia))|exact (H i ltac:(lia))].
 - exact (marker_digit k v i K ltac:(lia)).
Qed.
Lemma three_up d r C j :
 LvD d -> rapid d -> dlam d=lam2 -> j+3<=C ->
 (dM d<valueAt d r C j)%Z ->
 (tollL (dP d)<=valueAt d r C (j+3))%Z.
Proof.
 intros D A L J H0. apply (paid_mass d r C (j+3) D A J).
 assert (H:(capital d (dM d)<capital d (valueAt d r C j))%Z)
   by (unfold capital,vL;rewrite L;unfold lam2;nia).
 rewrite mass_mark in H by (exact D||lia).
 destruct A as (_ & Kp & M0 & _ & _ & T).
 assert (X:(capital d (tollL (dP d))<=50*capital d (dM d))%Z)
   by (unfold capital,vL;rewrite L;unfold lam2;nia).
 assert (N:(0<=capital d (dM d))%Z) by (unfold capital,vL;rewrite L;unfold lam2;nia).
 unfold gainAt in *. rewrite L in *.
 replace (C-j) with ((C-(j+3))+3) in H by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r in * by lia.
 set (a:=(muL lam2^Z.of_nat j)%Z) in *. set (b:=(lam2^Z.of_nat (C-(j+3)))%Z) in *.
 replace (a*(b*lam2^Z.of_nat 3)*capital d r)%Z with (lam2^Z.of_nat 3*(a*b*capital d r))%Z in H by ring.
 replace (a*muL lam2^Z.of_nat 3*b*capital d r)%Z with (muL lam2^Z.of_nat 3*(a*b*capital d r))%Z by ring.
 generalize dependent (a*b*capital d r)%Z. intros w H.
 let x:=eval vm_compute in (lam2^Z.of_nat 3)%Z in change (lam2^Z.of_nat 3)%Z with x in H.
 let x:=eval vm_compute in (muL lam2^Z.of_nat 3)%Z in change (muL lam2^Z.of_nat 3)%Z with x.
 lia.
Qed.
Definition seedGap k :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 rootFirst k C -> wideMarker d r C+2<=markerAt 2 C.
Definition seedCase k u m :=
 let C:=rootDate k in let j:=markerAt 2 C in
 (rootFirst k C /\ u=C /\ m=j) \/
 (~rootFirst k C /\ rootFull k C /\ u=S C /\ m=j) \/
 (rootEmpty k C /\ u=S C /\ m=S j).
Lemma seed_cases k U u m base :
 rootCase k (rootDate k) -> seedAt k U=(u,m,base) -> seedCase k u m.
Proof.
 intros Choice E. unfold seedAt in E. cbv zeta in E.
 destruct (first_dec k (rootDate k)) as [X|X].
 { injection E as <- <- _. left. tauto. }
 destruct (full_dec k (rootDate k)) as [Y|Y].
 { injection E as <- <- _. right. left. tauto. }
 destruct (slots k (rootDate k)) as [[[s0 G] a0] b].
 injection E as <- <- _. right. right.
 destruct Choice as [D|[D|D]];[contradiction|contradiction|tauto].
Qed.
Lemma seed_keep k u m :
 let d:=lowD k 3 in let r:=due k 0 in let C:=rootDate k in
 6<=k -> seedCase k u m ->
 C<=u<=S C /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros d r C K Case. unfold seedCase in Case. cbv zeta in Case. fold C in Case.
 pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 assert (Next:forall j,markerAt 2 C<=j<=S C ->
  forall t,canKeep d r (S C+t) (savedCount d r (S C) j t)).
 { intros j [P U]. destruct (root_next k C K F) as [W H].
   refine (keep_later d r (S C) j 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia))
    U _ H (root_later k C K F)).
   unfold fitsRow in *. fold d r in W. destruct W as [X|[X Y]];[left;lia|right;split;[lia|exact Y]]. }
 destruct Case as [(X & -> & ->)|[(_ & _ & -> & ->)|(_ & -> & ->)]].
 - destruct (first_initial k C K X) as [J H]. split;[lia|].
   exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _))
     M J H (root_marks k C K F)).
 - split;[lia|apply Next;lia].
 - split;[lia|apply Next;lia].
Qed.
Lemma first_row k u m :
 let d:=lowD k 3 in let r:=due k 0 in let C:=rootDate k in
 6<=k -> seedCase k u m -> seedGap k -> 0<wideMarker d r u ->
 wideMarker d r u+2<=m /\ validMarks k u m.
Proof.
 intros d r C K Case Gap Pos. unfold seedCase,seedGap in Case,Gap. cbv zeta in Case,Gap. fold C d r in Case,Gap.
 pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A]. change (viable d r) in V. change (rapid d) in A.
 pose proof V as (D & _ & B & _).
 pose proof (proj1 (room_digits k C ((C+1)/2) K (le_n _) (le_n _))) as Age.
 unfold clearanceExp in Age.
 set (j:=markerAt 2 C) in *. assert (Ej:j=(C+1)/2) by (unfold j,markerAt;lia).
 assert (HS:S C/2=(C+1)/2) by (f_equal;lia).
 destruct Case as [(X & -> & ->)|[(NF & Y & -> & ->)|(Z & -> & ->)]].
 - split;[exact (Gap X)|exact (initial_marks k K)].
 - destruct (full_last k C K Y) as [X|[P E]];[contradiction|].
   fold j in E. unfold rootFull in Y. fold d r j in Y.
   pose proof (advance_money d r C j 0 D B eq_refl ltac:(lia)) as Adv.
   change (retreat 0) with 17 in Adv.
   assert (Hj:j-17<=S C/2) by lia.
   assert (Hv:(AP (dP d)<valueAt d r (S C) (j-17))%Z).
   { destruct A as (_ & _ & _ & _ & T & _). lia. }
   destruct (reached_bar d r (S C) (j-17) Hj Hv) as [_ W].
   split;[fold j;lia|].
   apply marks_from;[exact K|lia|]. intros i I.
   destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) as (_ & _ & S3).
   change (boundary_at (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) with (rootLen k C) in S3.
   rewrite E in S3. exact (proj1 (Z.leb_le _ _) (S3 i I)).
 - destruct Z as [Ev Z]. fold d r C j in Z.
   assert (Lim:(dM d<valueAt d r C j)%Z).
   { pose proof (proj2 F) as NL. rewrite (limit_iff k C ltac:(lia)) in NL.
     unfold d,r,j. rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
     apply Z.nle_gt. exact NL. }
   pose proof (three_up d r C j D A eq_refl ltac:(lia) Lim) as T3.
   pose proof (advance_money d r C (j+3) 0 D B eq_refl ltac:(lia)) as Adv.
   change (retreat 0) with 17 in Adv.
   assert (Hv:(AP (dP d)<valueAt d r (S C) (j+3-17))%Z).
   { destruct A as (_ & _ & _ & _ & T & _). lia. }
   destruct (reached_bar d r (S C) (j+3-17) ltac:(lia) Hv) as [_ W].
   split;[fold j;lia|].
   apply marks_from;[exact K|lia|]. intros i I.
   exact (Z.le_trans _ _ _ (mark_order d r C i C j D B ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) Z).
Qed.
End lin3f18_sweep.

Module lin3i09_last.
Import lin3e697_mass lin3e659_bound lin3e699_pin lin3e715_top lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors
 lin3e504_hist lin3e547_product lin3e555_order lin3e669_origin lin3e9_unit lin3e715_compare lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3f18_marker.
Local Open Scope Z_scope.
Local Transparent base_power pK root_power.
Lemma two_cap X Y R t V :
 0<X -> 0<=R -> 0<t ->
 5*(Y*(lam2*lam2*t))<X ->
 V*X<=3*2^106*Y*R -> 5*(lam2*lam2)*(t*V)<=3*2^106*R.
Proof.
 intros P Q T A B.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
 assert (L:0<=5*(lam2*lam2)*t) by (unfold lam2;lia).
 replace (5*(lam2*lam2)*(t*V)*X) with (5*(lam2*lam2)*t*(V*X)) by ring.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ L B) _).
 replace (5*(lam2*lam2)*t*(3*2^106*Y*R)) with (3*2^106*R*(5*(Y*(lam2*lam2*t)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[lia|lia].
Qed.
Theorem two_bracket k q :
 (6<=k)%nat -> 5*measured k q<2^pK k ->
 gainAt lam2 q 0*startMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intros K H. pose proof (limit_floor k K) as D.
 assert (P:0<base_power k) by (unfold base_power,pK;apply Z.pow_pos_nonneg;lia).
 assert (R:0<=root_power k) by (unfold root_power;apply Z.pow_nonneg;lia).
 assert (T:0<lam2^Z.of_nat q) by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold measured in H.
 replace (Z.of_nat (q+2)) with (Z.of_nat q+2) in H by lia.
 rewrite Z.pow_add_r in H by lia.
 replace (lam2^2) with (lam2*lam2) in H by ring.
 replace (lam2^Z.of_nat q*(lam2*lam2)) with (lam2*lam2*lam2^Z.of_nat q) in H by ring.
 pose proof (two_cap _ _ _ _ _ P R T H (start_ceiling k ltac:(lia))) as B.
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 generalize dependent (lam2^Z.of_nat q*startMass k). intros x B.
 generalize dependent (vL lam2 (kap2K k) (AP (upperP k))). intros y D.
 generalize dependent (root_power k). intros w R B D.
 clear - R B D. unfold lam2 in *. lia.
Qed.
Local Open Scope nat_scope.
Theorem two_marker k q :
 let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> lastTurn k=q -> (5*measured k q<2^pK k)%Z -> 0<wideMarker d r q.
Proof.
 intros d r K E H.
 pose proof (proj1 (turn_spec k K)) as T. rewrite E in T.
 pose proof (room_past k _ K (root_date k K)) as Rm.
 destruct (bottom_ready k K) as [V A].
 pose proof (two_bracket k q K H) as B. rewrite initial_eq in B.
 exact (zero_under d r q V A ltac:(lia) B).
Qed.
End lin3i09_last.

Module lin3f19_count.
Import lin3e83_law lin3e137_cnt lin3e221_loop lin3e548_count lin3e699_guard lin3e699_bound lin3e699_space.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque Yq lin3e35_kap.P0K cntA lin3e696_room.lastRoom lastTurn.
Theorem last_count n :
 let k:=level n in 7<=k -> 2*(21+4*lastTurn k)+45<=cntA (S n) false.
Proof.
 intros k K. destruct (turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K)) as (H & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as L.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 pose proof (mature_room k (PeanoNat.Nat.lt_le_incl _ _ K)). lia.
Qed.
Corollary rows_count n :
 let k:=level n in 7<=k -> 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof. intros k K. pose proof (last_count n K). fold k in H. lia. Qed.
End lin3f19_count.

Module lin3f80_f17_row.
Import Individual62 lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured
 lin3e331_unit lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear
 lin3e717_paid lin3e594_prefix lin3e716_iter lin3e695_drop lin3e695_base lin3e717_lean lin3e718_object lin3e718_paid lin3e719_rewind lin3f17_item
 lin3e93_sweep lin3f17_row.
Local Opaque lin3e27_geo.lam2 rootDate valueAt wideMarker.
Lemma strip_paid_c mg f k u m q s :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> 0<h -> h<m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (paidRear d r u h (remainderAt d r u m h B)) 0inf=obj (den B 0inf).
Proof.
 intros d r h P R K U H J G Q V Pay A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (hs:=skipn h (passGaps d r u m)).
 destruct (remaining_marks k u m h G) as [Len T]. fold d r hs in Len,T.
 pose proof (paid_end k u (q+P+1) (PeanoNat.Nat.lt_le_incl _ _ K) U H ltac:(fold P;lia) Pay) as E.
 destruct (lin3f17_item.paid_train mg _ _ R (rowK_ok f) P q s L Q ltac:(lia) A) as (a & Tr & Va).
 destruct (row_unit mg P f s a _ _ hs (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) T E Tr Va)
   as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+(m-h)+(if f then 1 else 0)) with (q+P+1+3+length hs-(if f then 0 else 1))
     by (destruct f;lia). exact M.
 - intro B. unfold paidRear,remainderAt. fold P hs.
   rewrite (view_unit [sixGap P] P _ (trailRuns hs B) ltac:(clear - L P;lia)),trailRuns_den,markers. reflexivity.
Qed.
Lemma strip_lean_c mg f k u q s p gs :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+4+length gs+(if f then 1 else 0)) 3 e /\
  forall B,den (leanRear d r u h p (trailRuns gs B)) 0inf=obj (den B 0inf).
Proof.
 intros d r h P x R K U J T Q V E D A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (lean_middle k u (S (S q+j)) p (PeanoNat.Nat.lt_le_incl _ _ K) U ltac:(fold P;unfold j;(clear - F J L P V;lia)) (proj2 E) D) as G.
 destruct (lean_end_bounds k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold d r h P x in Z0. lia. }
 assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;lia).
 destruct (lin3f17_item.lean_train mg _ _ R (rowK_ok f) P p q s t L F Q ltac:(lia) A Z4 Z1 G)
   as (a & Tr & Va).
 fold j in Tr.
 destruct (row_unit mg P f s a _ _ gs (q+P+2) R L ltac:(lia) ltac:(lia) J T Out Tr Va)
   as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+4+length gs+(if f then 1 else 0)) with (q+P+2+3+length gs-(if f then 0 else 1))
     by (destruct f;(clear - F J L P Q Z4 t x;lia)). exact M.
 - intro B.
   match type of Out with endBounds _ _ ?g =>
     change (leanRear d r u h p (trailRuns gs B)) with
       (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns gs B))) end.
   rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns gs B) ltac:(lia)),trailRuns_den,markers.
   reflexivity.
Qed.
Theorem strip_turn_c mg f k u m q s :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros d r h P R K U H J (_ & _ & F & X & _) G Q V A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - pose proof Cost as Cost2. apply Z.leb_le in Cost2.
   destruct (strip_paid_c mg f k u m q s R K U H ltac:(fold d r h;lia) G Q V Cost2 A)
     as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split;[exact M|].
   intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
 - pose proof Cost as Cost2. apply Z.leb_gt in Cost2.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (remaining_marks k u m (S h) G) as [Len T]. fold d r gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) X (conj F Cost2))) as D.
   destruct (strip_lean_c mg f k u q s (fall d (valueAt d r u h)) gs R K U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split.
   + replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact M.
   + intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Theorem rewind_c mg k u m t :
 let d:=lowD k 3 in let r:=due k 0 in let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> sweepable k u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1+(if f then 1 else 0)<=limit P+savedCount d r u m t ->
 rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P (match t with 0=>f | S _=>false end) y 3 e /\
  y+savedCount d r u m t=w+t*(P+3)+m+(match t with 0=>0 | S _=>if f then 1 else 0 end) /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros d r P R K U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (lin3f79_base.vtrainC_okL [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & J & Step & G).
   fold d r in H,J,Step,G.
   set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   assert (Z:z<=m).
   { unfold z. clear -Can. induction t as [|t IH0];[exact (le_n _)|].
     pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V. fold d r in V.
     specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia. }
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   destruct (strip_turn_c mg f k (u+t) z w s R K ltac:(lia)
     H J Step G Q ltac:(fold d r h P;destruct f;lia) A) as (o1 & l1 & v & Run & D & I1).
   fold d r h P in D,I1.
   destruct (IH (fun a X=>Can a ltac:(clear - X;lia)) false (w+P+3+(z-h)+(if f then 1 else 0)) v
      ltac:(clear - J P Q h z;lia) ltac:(fold z;destruct f;(clear - J L P h z;lia)) D)
      as (o2 & l2 & e & y & Path & Rw & Y & I2).
   exists (fun x=>o1 (o2 x)),(l1+l2),e,y.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
   split;[destruct t;exact Rw|].
   split.
   + cbn [savedCount]. fold h. fold z in Y. destruct t,f;(clear - J P Y h z;lia).
   + intro B. cbn [rearAfter]. fold d r z. rewrite I1,I2. reflexivity.
Qed.
End lin3f80_f17_row.

Module lin3i09_gate.
Import lin3e787_stop lin3e699_guard lin3e699_bound lin3e699_space lin3e227_relay lin3e223_cycle lin3e221_blocks.
Local Opaque lin3e223_place.upperP lastTurn.
Theorem gates_last k :
 let q:=lastTurn k in 6<=k -> gates k (20+8*q+8) (S (S (3+2*q))).
Proof.
 intros q K. destruct (turn_spec k K) as (L & _ & Ok). fold q in L,Ok.
 pose proof (mature_room k K) as F.
 destruct q as [|p] eqn:E;[lia|].
 pose proof (proj2 (gates_exact k p K ltac:(lia)) (Ok p ltac:(lia))) as G.
 replace (20+8*S p+8) with (20+8*(p+2)) by lia.
 replace (S (S (3+2*S p))) with (3+2*(p+2)) by lia. exact G.
Qed.
Theorem enables_two k :
 let q:=lastTurn k in 6<=k -> chooseStop k q=CrossTwo ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))).
Proof.
 intros q K M. pose proof (stop_exact k q K eq_refl) as S0. rewrite M in S0.
 unfold stopSpec in S0. cbv zeta in S0. destruct S0 as [One _].
 unfold nextEight,twoExtra.
 replace (20+8*q+8+8) with (20+8*(q+2)) by lia.
 replace (S (S (S (S (3+2*q))))) with (3+2*(q+2)) by lia. exact One.
Qed.
End lin3i09_gate.

Module lin3v19_ctwo.
Import lin3e221_loop lin3k_phi lin3b2_rle lin3e20_zone lin3e227_relay lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_token
 lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e35_kap lin3e700_space lin3e787_stop lin3e699_guard lin3e478_moves lin3e705_end
 lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3e332_append lin3f01_site lin3f01_guard lin3f02_site lin3e707_train lin3e112_join
 lin3f10_guard lin3f10_entry lin3f11_walk lin3f12_gap lin3e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3f13_dead lin3f14_dead
 lin3f14_child lin3e716_iter lin3e787_seed lin3e787_visit lin3e714_train lin3e707_token lin3f11_child lin3f16_older lin3f17_row lin3e696_law
 lin3f18_sweep lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem child_gap_two n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 tailData n q rear CrossTwo h a t g R -> (L6K k<=g)%N ->
 exists d w c obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len d /\ afterM 17 k b w c d /\
  (c=2 \/ b=true /\ c=4) /\
  w+2+(if b then 2 else 0)=PK k+4+u*(PK k+3)+t+offM false u /\
  2*PK k+5<=w /\ 1<=t /\ 1<=u /\ 2*t+2*u<=cntA m false+2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den R 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Stop Ar TD Pay.
 destruct (four_single n K4) as (Ev & Lc). fold m in Ev,Lc.
 destruct (lin3i05_series.two_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm & U1).
 fold m k u in Ser,Sm,U1.
 assert (Hg:g=N.of_nat (6*Lp (PK k))).
 { destruct TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. tauto. }
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct (child_entry m Fb ltac:(unfold k,level in K7;unfold m;lia) Ev Lc) as (d0 & P & D0).
 change (S m+2) with k in P,D0.
 assert (Ts:tailSeed m=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in *.
 destruct (large_scale k K) as (Big & _).
 assert (R0:rOK 17) by (unfold rOK;lia).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);(clear;lia)).
 assert (C:PK k+4+u*(PK k+3)+t+1+offM false u<=lin3e707_train.ceiling k+(1+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   assert (u<=P0K k) by lia. assert (t<=P0K k) by lia.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) H). (clear - Big Cs H0 H1 OM Room2 Sm U1 k m u; nia). }
 destruct (lin3f80_f12_size.series_walkS 17 k g t _ u _ R0 K Ser false (PK k+4) d0
   ltac:(unfold PK;lia) C D0) as (d1 & w & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 fold b in Lv.
 assert (PKb:422<=PK k) by (unfold PK;lia).
 destruct (gap_six 17 k b w xs d1 R0 K ltac:(clear - PKb W0 k;lia) ltac:(clear - C I k u;lia) Bx Lv) as (d & V & Af).
 rewrite <-Hg in V.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Step (lin3f79_base.vtrainC_okL _ _ _ V))) as Run.
 exists d. do 4 eexists. split;[exact Run|]. split;[exact Af|].
 split.
 { unfold resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 split;[destruct b;lia|]. split;[destruct b;(clear - PKb W0 k;lia)|].
 split;[exact T1|]. split;[exact U1|]. split;[exact Sm|].
 assert (J:finalPlan n h<>[]).
 { unfold finalPlan. intro X. apply (f_equal (@length _)) in X.
   rewrite plan_length in X. discriminate. }
 unfold incoming,rearRuns. fold k. change (S m+2) with k.
 rewrite (reset_G k g _ J),(Eq R),!markers. reflexivity.
Qed.
Theorem child_dead_two n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 tailData n q rear CrossTwo h a t g R -> (L6K k<=g)%N ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  (if b then margin 18 (p4 (upperP k)) KE 0 w 3 e else margin 18 (p4 (upperP k)) KV 0 w 3 e) /\
  w+(if b then 2 else 0)=2*PK k+5+u*(PK k+3)+t+offM false u /\
  1<=t /\ 2*t+2*u<=cntA m false+2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Stop Ar Gt En U4 TD Pay.
 destruct (child_gap_two n q rear h a t g R Fb K7 K4 Room Room2 Stop Ar TD Pay)
   as (d0 & w0 & c & obj & len & Run & Af & Cc & Sz & Wl & T1 & U1 & Sm & I).
 fold m k u b in Run,Af,Cc,Sz,Wl,I,Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by (clear - K7 k;lia).
 destruct TD as (_ & s & mm & CD & TDm). cbv zeta in TDm. fold k in CD,TDm.
 destruct TDm as (_ & _ & _ & HR).
 destruct (lin3h96_gap.crossing_gap k _ _ s mm K Gt En CD) as ((Wlo & Whi) & Wr).
 assert (Ej:firstIndex false (18+4*q)=nextEight (20+8*q+8)) by (unfold firstIndex,origin,nextEight;lia).
 assert (Ed:3+2*(q+2)=twoExtra (S (S (3+2*q)))) by (unfold twoExtra;lia).
 rewrite Ej,Ed in HR.
 set (wd:=lowerGap k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) (bigToken s mm)) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKb:422<=PK k) by (unfold PK;(clear - Big k;lia)).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);(clear;lia)).
 assert (U1b:u<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (C:w0+PK k+1<=lin3e707_train.ceiling k).
 { unfold PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1b). destruct b;(first [clear - Cs Ed H Mu4 OM PKb Room2 Sm Sz T1 U2 U4 Wr k m u wd; (clear - Cs H Mu4 OM PKb Sm Sz T1 U4 Wr k m u wd; nia) | clear - Cs Ed H Mu4 OM PKb Room2 Sm Sz U2 U4 Wr k m u wd; nia | nia]). }
 pose proof (small_cost (P0K k) (w0+PK k) ltac:(clear - Big k;lia) ltac:(unfold lin3e707_train.ceiling in C;(clear - C k;lia))) as V.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - PKb U4 k u; lia). }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (R17:rOK 17) by (unfold rOK;(clear;lia)).
 assert (R18:rOK (17+1)) by (unfold rOK;lia).
 destruct (dead_lift 17 k b w0 c (N.of_nat wd) (p4 (upperP k)) d0 R17 R18
   K ltac:(unfold PK in Wl;(clear - Big Wl k; lia)) C ltac:(tauto) Y64
   (lift_ok 17 (upperP k) (w0+PK k) R17 ltac:(unfold upperP,Pnx;destruct b;(clear - Mu4 PKb Sz T1 U4 k u; lia)))
   ltac:(rewrite nat_N_Z;(clear - B2 Up V Whi Wlo Y64 k wd; lia)) Af) as (e & E & Me).
 rewrite Wr in Me. change (17+1)%Z with 18%Z in Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.word_lawL _ _ _ _ E)) as Run2.
 exists e,(w0+PK k+3). do 2 eexists. split;[exact Run2|].
 split;[destruct b;exact Me|].
 split;[destruct b;(clear - Sz k u;lia)|]. split;[exact T1|]. split;[exact Sm|].
 rewrite I,HR,dead_render. reflexivity.
Qed.
Theorem child_older_two n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 4<=u ->
 tailData n q rear CrossTwo h a t g R -> (L6K k<=g)%N ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) KE 0 w 3 e /\
  w+(if b then 2 else 1)=2*PK k+5+u*(PK k+3)+t+offM false u+length (previousGaps k q) /\
  length (previousGaps k q)<=q/2 /\ 1<=t /\ 2*t+2*u<=cntA m false+2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den rear 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Last Stop Ar U4 TD Pay.
 assert (Gt:gates k (20+8*q+8) (S (S (3+2*q)))) by (rewrite <-Last;exact (lin3i09_gate.gates_last k (PeanoNat.Nat.lt_le_incl _ _ K7))).
 assert (En:enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q))))).
 { rewrite <-Last. apply (lin3i09_gate.enables_two k (PeanoNat.Nat.lt_le_incl _ _ K7)). rewrite Last. exact Stop. }
 destruct (child_dead_two n q rear h a t g R Fb K7 K4 Room Room2 Stop Ar Gt En U4 TD Pay)
   as (e0 & w0 & obj & len & Run & Mg & Sz & T1 & Sm & I).
 fold m k u b in Run,Mg,Sz,I,Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (PKb:422<=PK k) by (unfold PK;lia).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (U1:u<=P0K k) by (clear - Big Cs Sm T1 k m u;lia). assert (U2:t<=P0K k) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (older_count k q K7) as Oc.
 pose proof (last_small k) as Ls. rewrite Last in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;(clear;lia)).
 destruct (lin3e715_saved.saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Len & Tg).
 assert (Pos:0<length (previousGaps k q)).
 { rewrite Len. apply (lin3i09_last.two_marker k q (PeanoNat.Nat.lt_le_incl _ _ K7) Last).
   unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 set (P:=upperP k) in *.
 assert (P128:128<=P) by (unfold P,upperP,Pnx,PK;lia).
 assert (W64:64<=w0) by (unfold PK in *;destruct b;lia).
 assert (WL:w0+length (previousGaps k q)<=limit P).
 { unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1). destruct b;(first [clear - Cs H Ls Mu4 OM Oc P P128 PKb Pos Q2 Room2 Sm Sz U4 W64 k m u; (clear - Cs H OM Oc P P128 PKb Q2 Room2 Sm Sz U4 k m u; nia) | clear - Cs H Ls Mu4 OM Oc P P128 PKb Q2 Room2 Sm Sz U4 W64 k m u; nia | nia]). }
 assert (R18:rOK 18) by (unfold rOK;lia).
 assert (R19:rOK 19) by (unfold rOK;lia).
 assert (Lf:(lin3xs6_rel.liftR 18 (p4 P) w0)).
 { apply (lift_ok 18 P w0 R18). unfold P,upperP,Pnx. destruct b;lia. }
 pose proof (four_pos P) as Fp.
 assert (Y64:(64<=p4 P)%Z) by (apply big_price;exact P128).
 assert (Mg19:if b then margin 19 (p4 P) KE 0 w0 3 e0 else margin 19 (p4 P) KV 0 w0 3 e0).
 { destruct b;exact (lift_reserve 18 (p4 P) (p4 P) _ _ _ _ _ ltac:(clear;lia) ltac:(clear - Fp P;lia) ltac:(clear - Fp P;lia) Lf Mg). }
 assert (Tail:exists e,vtrain e0 (previousGaps k q)=Some e /\
   margin 19 (p4 P) KE 0 (w0+length (previousGaps k q)-(if b then 0 else 1)) 3 e).
 { destruct b.
   - destruct (tagged_train 19 P KE 0 (previousGaps k q) ltac:(lia) P128 ltac:(discriminate) Tg w0 e0 W64 WL Mg19)
       as (e & E & Me).
     exists e. split;[exact E|]. rewrite Nat.sub_0_r. exact Me.
   - destruct (previousGaps k q) as [|g0 gs] eqn:EG;[cbn [length] in Pos;lia|].
     pose proof (Forall_inv Tg) as ((Lo & Hi) & R3). pose proof (Forall_inv_tail Tg) as Tg2.
     cbn [length] in WL.
     pose proof (small_cost P w0 P128 ltac:(unfold limit in WL;lia)) as Sc.
     destruct (lin3i05_turn.turn_v 19 (p4 P) 0 w0 e0 g0 R19 Y64 W64 Mg19 ltac:(lia) Hi) as (d & Vd & Md).
     rewrite R3 in Md.
     destruct (tagged_train 19 P KE 0 gs ltac:(clear;lia) P128 ltac:(discriminate) Tg2 w0 d W64 ltac:(clear - P WL;lia) Md)
       as (e & E & Me).
     exists e. split;[cbn [vtrain];rewrite Vd;exact E|].
     cbn [length]. replace (w0+S (length gs)-1) with (w0+length gs) by lia. exact Me. }
 destruct Tail as (e & E & Me).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vtrainC_okL _ _ _ E)) as Run2.
 exists e,(w0+length (previousGaps k q)-(if b then 0 else 1)). do 2 eexists. split;[exact Run2|].
 split;[exact Me|]. split;[destruct b;(clear - Mu4 PKb Pos Sz T1 k u;lia)|]. split;[exact Oc|]. split;[exact T1|]. split;[exact Sm|].
 rewrite I,trailRuns_den,markers. reflexivity.
Qed.
End lin3v19_ctwo.
