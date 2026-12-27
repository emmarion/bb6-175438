(* 34 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e267_to_e581_range
 e272_to_e501_sheet e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e305_to_e311_small e309_factors_to_numbers e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices
 e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e51_to_e111_item e522_to_e566_weight
 e544_to_h24_row e547_to_h17_limit e549_to_i12_two e565_to_exv_law e569_to_e597_land e570_to_e617_path e575_gate_to_gate e585_to_e684_depth
 e586_to_e762_edge e645_to_e665_all e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_e698_second e714_to_x04_gap
 e725_space_to_space e732_to_v12_mid e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e93_to_e612_life f17_to_h93_rows m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e648_initial.
Import Individual62 lin3e584_row lin3e641_begin lin3e584_plan lin3e9_inv lin3e591_orbit lin3e644_width lin3e616_small lin3e597_cut lin3e568_lead
 lin3e550_first lin3e644_row lin3e648_mark lin3e648_rules lin3e599_bill lin3e598_fund lin3e585_unit lin3e647_price lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lamNext lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lin3e39_inst.lam3
 lin3e566_law.thirdBase lin3e573_order.capital lin3e570_row.rowPrice lin3e566_weight.childWeight lin3e39_inst.lamT lin3e302_pure.factor profile amount
 adjustment.
Lemma fourth_facts6 k a :
 k=a+6 -> rowFacts k 0 (amount k 0) a (adjustment 0).
Proof.
 intro E. assert (K:6<=k) by lia.
 destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 split.
 - split;[exact (fourth_credit6 k a E)|].
   split;[|exact (proj1 (proj1 (fourth_band k x y K X Y)))].
   pose proof (digits_four k x y _ K X Y (le_n _)) as V. rewrite <-(initial_plan k y 0 0) in V.
   pose proof (proj2 (width15 127 _ _ V) ltac:(change (128<=185)%nat;lia)) as H.
   apply Z.mod_divide in H;[|unfold mZ;apply Z.pow_nonzero;lia].
   unfold deep_div. rewrite p4_eq. exact H.
 - split;[exact (initial_coeff 0)|]. intros t U [J V].
   pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x U X);lia)) as A.
   pose proof (account_offset k x y t 0 U X A J V) as H.
   rewrite (proj2 (proj2 (proj2 (start_link k x y K X Y)))) in H. exact H.
Qed.
Lemma fourth_facts k a :
 k=a+7 -> rowFacts k 0 (amount k 0) (S a) (adjustment 0).
Proof. intro E. exact (fourth_facts6 k (S a) ltac:(lia)). Qed.
Theorem initial_rules k a h :
 k=a+7 -> rowRules (profile k 0) (amount k 0) h /\ rowRules (profile k 1) (amount k 1) h.
Proof.
 intro E. split.
 - exact (profile_rules k 0 _ _ _ h ltac:(lia) ltac:(lia) (fourth_facts k a E) (fun _=>eq_refl)).
 - exact (profile_rules k 1 _ _ _ h ltac:(lia) ltac:(lia) (facts_first k a E) (fun _=>eq_refl)).
Qed.
End lin3e648_initial.

Module lin3e726_cap.
Import lin3e9_unit lin3e20_zone lin3e41_tow lin3e223_place lin3e573_order lin3e669_align lin3e659_bound lin3e664_prefix lin3e717_cap lin3e318_three
 lin3e437_six lin3e554_source lin3e725_tag.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K wideMarker lin3e653_start.horizonX initialUpper.
Lemma second_ready k : (6<=k)%nat -> viable (secondD k) (initialUpper k) /\ rapid (secondD k).
Proof. intro K. split;[exact (proj1 (plain_second k K))|apply middle_rapid;lia]. Qed.
Lemma second_digit k u j : (6<=k)%nat -> (j<u)%nat ->
 valueAt (secondD k) (initialUpper k) u j mod 4=3.
Proof. intros K J. exact (plain_digit _ _ _ _ (plain_second k K) J). Qed.
Lemma floor_second k u j :
 (6<=k)%nat -> (j<=u)%nat -> 0<=valueAt (secondD k) (initialUpper k) u j.
Proof.
 intros K J. pose proof (floor_value _ _ _ _ (proj1 (second_ready k K)) J) as H.
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 (second_ready k K))))))) H).
Qed.
Theorem second_ceiling k u :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in
 (6<=k)%nat -> (0<h)%nat -> valueAt d r u h<=4*AP ((Pnx (upperP k))).
Proof.
 intros d r h K H. pose proof (proj1 (second_ready k K)) as V.
 destruct (usable d r u V) as (J & _ & B). fold h in J,B.
 pose proof (Nat.Div0.mul_div_le u 2).
 specialize (B (h-1)%nat ltac:(lia)).
 pose proof (floor_second k (u-1) (h-1) K ltac:(lia)) as L. fold d r in L.
 pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
 replace (S (h-1)) with h in E by lia.
 change (dlo d<=valueAt d r u (h-1)<=AP ((Pnx (upperP k)))) in B. lia.
Qed.
End lin3e726_cap.

Module lin3e726_digits.
Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e39_inst lin3e41_tow lin3e83_law lin3e223_place lin3e548_count lin3e573_order lin3e641_early
 lin3e641_seed lin3e653_start lin3e665_align lin3e717_digits lin3e41_fin lin3e437_six lin3e554_source lin3e725_tag.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K kap3K lam3 horizonX initialUpper.
Lemma scales_late a : (256+16*a<=bound_age (S (S (S a))))%nat.
Proof.
 induction a as [|a IH];[cbn;lia|].
 change (256+16*S a<=4*bound_age (S (S (S a)))+12)%nat. lia.
Qed.
Lemma second_room k u j :
 (7<=k)%nat -> (horizonX k<=u)%nat -> (j<=(u+1)/2)%nat ->
 (j+clearanceExp k<=u /\ 2*clearanceExp k<=PbK k /\ clearanceExp k<=Pnx (upperP k))%nat.
Proof.
 intros K A J.
 pose proof (early_limit k (k-7) _ ltac:(lia) (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K))).
 pose proof (scales_late (k-7)). pose proof (psize k ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le (u+1) 2).
 unfold clearanceExp,upperP,Pnx,PbK,pK in *. unfold PK. lia.
Qed.
Lemma clock_digits d r c cap j a u :
 LvD d -> (4|dlam d) ->
 (forall t,(2*S t<=cap)%nat -> (dkap d+(dlam d-1)*c) mod mZ t=0) ->
 (j+a<=u)%nat -> (2*a<=cap)%nat ->
 exists w,valueAt d r u j-c=w*4^Z.of_nat a.
Proof.
 intros L [b B] Res. revert u. induction a as [|a IH];intros u A T.
 - exists (valueAt d r u j-c). cbn [Z.of_nat]. ring.
 - destruct u as [|u];[lia|]. destruct (IH u ltac:(lia) ltac:(lia)) as [w W].
   pose proof (Res a T) as E.
   apply Z.mod_divide in E;[|pose proof (mZ_pos a);lia].
   destruct E as [v V]. unfold mZ in V.
   rewrite aged_mark by (exact L||lia).
   exists (b*w+v).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in V |- * by lia.
   rewrite Z.mul_add_distr_r.
   replace (b*w*(4*4^Z.of_nat a)) with (dlam d*(w*4^Z.of_nat a)) by (rewrite B;ring).
   rewrite <-W,<-V. ring.
Qed.
Lemma show_dkap k : dkap (secondD k)=kap3K k.
Proof. exact (eq_sym (kap3K_T k)). Qed.
Lemma show_dlam k : dlam (secondD k)=lam3.
Proof. exact (eq_sym lam3_T). Qed.
Theorem second_digits k u j :
 (7<=k)%nat -> (horizonX k<=u)%nat -> (j<=(u+1)/2)%nat ->
 exists w,valueAt (secondD k) (initialUpper k) u j-c3z k=w*4^Z.of_nat (clearanceExp k).
Proof.
 intros K U J. destruct (second_room k u j K U J) as (A & B & _).
 refine (clock_digits _ _ _ _ _ _ _ (proj1 (proj1 (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)))) _ _ A B).
 - change (4|lam3). destruct lam3_div16 as [a E]. exists (a*4^15). rewrite E. ring.
 - intros t H. rewrite (show_dkap k), (show_dlam k). exact (hres3_K k t ltac:(lia) H).
Qed.
End lin3e726_digits.

Module lin3e726_gap.
Import lin3e20_zone lin3e38_lvl lin3e38_sz lin3e39_inst lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e573_order lin3e653_start
 lin3e714_train lin3e717_digits lin3b1_jump lin3e437_six lin3e554_source lin3e726_scale lin3e726_digits.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K kap3K lam3 horizonX initialUpper.
Lemma higher_multiple k x :
 (7<=k)%nat -> (clearanceExp k<=(Pnx (upperP k)))%nat ->
 (exists w,x-c3z k=w*4^Z.of_nat (clearanceExp k)) ->
 exists z,z<>0 /\ 3*(tollL ((Pnx (upperP k)))-x)=z*4^Z.of_nat (clearanceExp k)+adjust k.
Proof.
 intros K L [w W]. set (P:=(Pnx (upperP k))) in *.
 destruct (pow4_div (clearanceExp k) P L) as [b B].
 pose proof (L_A P (regPL k 2 ltac:(lia))) as G.
 unfold tollL. rewrite (UK_R P (regPL k 2 ltac:(lia))).
 exists (32*b-3*w).
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=
   (32*b-3*w)*4^Z.of_nat (clearanceExp k)+adjust k).
 { unfold adjust. fold P. rewrite Z.mul_sub_distr_r,<-!Z.mul_assoc. lia. }
 split;[|exact E]. intro N. rewrite N,Z.mul_0_l in E. unfold adjust in E. lia.
Qed.
Theorem second_clearance k u j y :
 let P:=(Pnx (upperP k)) in let x:=valueAt (secondD k) (initialUpper k) u j in
 (7<=k)%nat -> (horizonX k<=u)%nat -> (j<=(u+1)/2)%nat -> (y<=limit P)%nat ->
 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Proof.
 intros P x K U J Y.
 destruct (higher_multiple k x K (proj2 (proj2 (second_room k u j K U J)))
    (second_digits k u j K U J)) as (z & N & E).
 destruct (second_scale k y K Y) as [A B]. fold P in E. pose proof (BQ_ge y).
 set (M:=4^Z.of_nat (clearanceExp k)) in *.
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
 - pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e726_gap.

Module lin3e726_lean.
Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e38_sz lin3e223_place lin3e227_upper lin3e573_order lin3e653_start lin3e665_align lin3e714_train
 lin3e717_digits lin3e657_gap lin3e659_bound lin3e664_prefix lin3e707_cost lin3e717_paid lin3e437_six lin3e554_source lin3e717_lean lin3e726_digits
 lin3e93_sweep lin3e726_cap.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate valueAt p4 lin3e38_k2.kap2K wideMarker horizonX initialUpper.
Lemma second_old k u j :
 let d:=secondD k in let r:=initialUpper k in
 let x:=valueAt d r u j in let z:=valueAt d r (u-1) j in
 (7<=k)%nat -> (j<u)%nat -> 0<=3*z<=x.
Proof.
 intros d r x z K J.
 pose proof (floor_second k (u-1) j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as Z. fold d r z in Z.
 destruct (second_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V (A & B & _)].
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x z in E. fold d in A,B. nia.
Qed.
Theorem second_lean_end k u y :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in
 let P:=(Pnx (upperP k)) in let x:=valueAt d r u h in let D:=tollL P-x in
 let g:=Z.of_N (gapAt d r u h)-4*D-12 in
 (7<=k)%nat -> (horizonX k<=u)%nat -> (y<=limit P)%nat ->
 AP P<x<tollL P ->
 0<=3*D+12<=64*p4 P /\ endBounds P y (Z.to_N g).
Proof.
 intros d r h P x D g K U Y H.
 pose proof (proj1 (usable d r u (proj1 (second_ready k (PeanoNat.Nat.lt_le_incl _ _ K))))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (second_room k u h K U ltac:(apply Nat.div_le_lower_bound;lia))) as Age.
 unfold clearanceExp in Age.
 pose proof (regPL k 2 ltac:(lia)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (second_old k u h K ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold d r D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y).
   fold D in G. lia.
 - pose proof (second_digit k (u-1) h (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as Digit. fold d r z in Digit.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);unfold P,upperP,Pnx;lia).
   lia.
Qed.
End lin3e726_lean.

Module lin3e726_paid.
Import lin3e20_zone lin3e38_lvl lin3e38_sz lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e573_order lin3e653_start lin3e714_train
 lin3e0_fastphi lin3e108_end lin3e659_bound lin3e664_prefix lin3e675_drop lin3e717_paid lin3e437_six lin3e554_source lin3e726_gap lin3e93_sweep
 lin3e726_cap.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate valueAt p4 lin3e38_k2.kap2K wideMarker horizonX initialUpper.
Lemma second_toll_digit k : (7<=k)%nat -> tollL ((Pnx (upperP k))) mod 4=0.
Proof.
 intro K. unfold tollL. rewrite (UK_R ((Pnx (upperP k))) (regPL k 2 ltac:(lia))).
 unfold upperP,Pnx. lia.
Qed.
Theorem second_paid_end k u y :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in
 let P:=(Pnx (upperP k)) in let x:=valueAt d r u h in
 (7<=k)%nat -> (horizonX k<=u)%nat -> (0<h)%nat -> (y<=limit P)%nat ->
 tollL P<=x -> endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros d r h P x K U J Y A.
 pose proof (proj1 (usable d r u (proj1 (second_ready k (PeanoNat.Nat.lt_le_incl _ _ K))))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (second_clearance k u h y K U ltac:(apply Nat.div_le_lower_bound;lia) Y) as D.
 fold d r x P in D. pose proof (BQ_ge y).
 apply end_form.
 - pose proof (second_ceiling k u (PeanoNat.Nat.lt_le_incl _ _ K) J) as V. fold d r h P x in V.
   pose proof (regPL k 2 ltac:(lia)) as L. change (RegSz P) in L.
   rewrite (AP_R _ L) in V. pose proof (L_A P L). unfold tollL.
   rewrite (UK_R P L),p4_eq. split;[unfold tollL in D,A;rewrite (UK_R P L) in D,A;lia|lia].
 - pose proof (second_digit k u h (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as E. fold d r x in E.
   pose proof (second_toll_digit k K) as F. fold P in F. lia.
Qed.
Theorem second_lean_middle k u y K :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in
 let P:=(Pnx (upperP k)) in let x:=valueAt d r u h in let D:=tollL P-x in
 (7<=k)%nat -> (horizonX k<=u)%nat -> (y<=limit P)%nat ->
 x<tollL P -> dropAt d x K -> BQ y<=Z.of_N (6*LpF K).
Proof.
 intros d r h P x D A U Y E (J & G & _).
 pose proof (proj1 (usable d r u (proj1 (second_ready k (PeanoNat.Nat.lt_le_incl _ _ A))))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (second_clearance k u h y A U ltac:(apply Nat.div_le_lower_bound;lia) Y) as L.
 fold d r x P in L. pose proof (BQ_ge y).
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
 change (0<=UKg K-(UKg P-x)) in G.
 rewrite (UKg_gen _ (proj1 J)),UKg_C in G. fold (tollL P) in G. lia.
Qed.
End lin3e726_paid.

Module lin3e727_rewind.
Import Individual62 lin3r_rules lin3e20_zone lin3e223_place lin3e659_bound lin3e714_train lin3e716_iter lin3e437_six lin3e554_source lin3e653_start
 lin3e725_tag lin3e727_object.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX initialUpper.
Definition second_guards k u m t :=
 let d:=secondD k in let r:=initialUpper k in
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ h+2<=z /\ canKeep d r v z /\ pricesFit d r v z.
End lin3e727_rewind.

Module lin3e727_after.
Import Individual62 lin3r_rules lin3e20_zone lin3e223_place lin3e671_law lin3e716_iter lin3e668_law lin3e437_six lin3e554_source lin3e653_start
 lin3e221_loop lin3e725_space lin3e727_object lin3e727_rewind.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2 lin3h15_e505_pay.exitPay finalCall horizonX initialUpper
 rearAfter.
Definition twoGuards k C :=
 let x:=horizonX k in second_guards k x (x/2) (secondTurns k C).
End lin3e727_after.

Module lin3e728_guard.
Import Individual62 lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e675_zero lin3e716_iter lin3e437_six lin3e548_cut lin3e554_source
 lin3e668_law lin3e650_second lin3e653_start lin3e665_early lin3e695_low lin3e9_unit lin3e663_rate lin3e725_tag lin3e725_space lin3e726_cap
 lin3e727_rewind lin3e727_after.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e544_head.rootShape lin3e558_idle.rootStock
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX finalCall rearAfter.
Definition endsFit k C :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 2<=x/2 /\ (AP (dP d)<valueAt d r x (x/2-2))%Z /\
 (valueAt d r (finalCall C) 0<=AP (dP d))%Z.
Lemma original_tags k :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 7<=k -> pricesFit d r x (x/2).
Proof.
 intros d r x K.
 destruct (proj1 (second_loss k x (PeanoNat.Nat.lt_le_incl _ _ K) (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)))) as (Lv & Pos & X & (_ & T) & _).
 destruct (proj2 (second_ready k (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & M & _).
 fold d r in Lv,Pos,T,M. set (v:=x-1) in *.
 change (valueAt d r v (v/2)<=dM d)%Z in T.
 pose proof (Nat.div_mod x 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
 pose proof (Nat.div_mod v 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
 assert (B:x/2<=v /\ x/2<=S (v/2)) by (unfold v in *;lia).
 replace x with (S v) at 1 by (unfold v;lia).
 apply tags_before;[exact (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K))|lia|].
 intros i I. exact (Z.le_trans _ _ _ (mark_order d r v i v (v/2) Lv Pos ltac:(lia)
    ltac:(lia) (le_n _) ltac:(lia)) (Z.le_trans _ _ _ T M)).
Qed.
Theorem two_ends k C :
 7<=k -> lin3e548_cut.firstOver k C -> endsFit k C -> twoGuards k C.
Proof.
 intros K F (A & B & E).
 set (x:=horizonX k) in *. set (m:=finalCall C) in *.
 set (d:=secondD k) in *. set (r:=initialUpper k) in *.
 pose proof (proj1 (final_bounds k C (PeanoNat.Nat.lt_le_incl _ _ K) F)) as Bound. fold x m in Bound.
 pose proof (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as X. destruct (second_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 destruct (reached_bar d r x (x/2-2) ltac:(lia) B) as [U L].
 assert (Fit:lin3e675_zero.fitsRow d r x (x/2)) by (left;lia).
 pose proof (Nat.Div0.mul_div_le x 2).
 pose proof (keep_later d r x (x/2) 1 V eq_refl Rap (later_second k x (PeanoNat.Nat.lt_le_incl _ _ K) X) ltac:(lia)
    Fit U (second_marks k x (PeanoNat.Nat.lt_le_incl _ _ K) X)) as Next.
 unfold twoGuards,second_guards,secondTurns. cbv zeta. fold d r x m.
 intros a J. pose proof (Next a) as Y.
 assert (Z:0<wideMarker d r (x+a)).
 { pose proof (proj1 (proj2 (proj2 Y))) as G. unfold forced in G.
   destruct (wideMarker d r (x+a));[|lia].
   pose proof (mark_order d r (x+a) 0 m 0 (proj1 V) (proj1 (proj2 (proj2 V)))
     ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)). lia. }
 split;[exact Z|]. split;[|split;[exact Y|]].
 - destruct a as [|a];cbn [savedCount];[rewrite Nat.add_0_r;lia|].
   pose proof (proj2 (next_bar d r (x+a) 1 (proj1 V) (proj1 (proj2 (proj2 V)))
     eq_refl (proj1 (proj2 (proj2 (Next a)))))) as D.
   change (retreat 1) with 73 in D. rewrite (Nat.add_succ_r x a) in Z |- *. lia.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. exact (original_tags k K).
   + rewrite Nat.add_succ_r. exact (emitted_tags d r (x+a) (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K))).
Qed.
End lin3e728_guard.

Module lin3e728_ends.
Import lin3e697_pair lin3e698_second lin3e668_law lin3e728_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e549_second.basePrice lin3e305_room.row_scale lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass
 lin3e83_law.pK lin3e39_inst.lam3 lin3e302_pure.factor lin3e653_start.horizonX lin3e549_normal.accepts lin3e554_source.initialUpper.
Lemma final_call_seven : finalCall 3391=844.
Proof. vm_compute. reflexivity. Qed.
End lin3e728_ends.

Module lin3e734_room.
Import Individual62 lin3e20_zone lin3e223_place lin3e653_start lin3e221_loop lin3e546_cut lin3e548_cut lin3e549_bounds lin3e550_first lin3e641_seed
 lin3e641_early lin3e668_law lin3e671_law lin3e725_space lin3e727_after.
Local Opaque lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend lin3e257_div.token lin3e570_row.rowPrice
 lin3e271_full.train_cost lin3e93_sweep.p4 lin3e554_source.initialUpper horizonX rootDate.
Lemma old_enough k : 7<=k -> 829<=horizonX k.
Proof.
 intro K. pose proof (early_limit k (k-7) _ ltac:(lia) (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K))) as V.
 assert (B:forall a,9<=bound_age a) by (induction a;cbn [bound_age];lia).
 pose proof (B (k-7)). cbn [bound_age] in V. lia.
Qed.
End lin3e734_room.

Module lin3e735_plain.
Import Individual62 lin3e20_zone lin3e38_lvl lin3e725_tag lin3e41_fin lin3e653_start lin3e27_geo lin3e39_inst lin3e566_law lin3e597_order
 lin3e597_fund.
Local Opaque lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend lin3e257_div.token lin3e570_row.rowPrice
 lin3e271_full.train_cost lin3e93_sweep.p4 lin3e554_source.initialUpper horizonX lin3e671_law.rootDate lin3e93_sweep.vtrain thirdValue
 lin3e570_row.rowFund horizonY lin3e565_tail.thirdLength.
Lemma tier_residue k i : 6<=k ->
 forall x,((lamT i*x+kapT k i) mod 4=3)%Z.
Proof.
 intros K x.
 assert (D:forall j,(4 | lamT j)%Z).
 { induction j as [|j [v V]].
   - exists 17079353344%Z. reflexivity.
   - change (4 | lamNext (lamT j))%Z. unfold lamNext. rewrite V.
     exists (4*(v*muL (v*4))^2)%Z. ring. }
 rewrite (res_auto 4 _ _ (cT k i) x ltac:(lia) (D i)).
 - exact (cT_mod4 k ltac:(lia) i).
 - apply (res_tower k 0 i ltac:(lia)). pose proof (Hj9 k ltac:(lia));lia.
Qed.
Theorem plain_third k : 6<=k -> plainRow (d4K k 0 0 0) (thirdValue k 0).
Proof.
 intro K. pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 destruct (band_regular k _ ltac:(lia) X) as [[Lo _] V].
 pose proof (proj2 (fund_regular k _ _ 0 ltac:(lia) X Y
    ltac:(pose proof (proj1 Y);pose proof (proj1 (proj2 Y));lia)) (proj1 Y)) as F.
 split.
 - exact (conj (proj1 (proj1 F)) (conj (regPL k 3 ltac:(lia)) (conj V Lo))).
 - split;[|exact (tier_residue k 2 K)].
   change (Pnx (PL k 2) mod 4=0). apply Nat.mod_divide;[lia|].
   exists (PL k 2+2). unfold Pnx. lia.
Qed.
End lin3e735_plain.

Module lin3e735_train.
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e96_ind lin3e107_cfold lin3e608_fold lin3e714_train lin3e727_six lin3e41_tow
 lin3e570_row lin3e570_block lin3e725_tag lin3e729_slots lin3e727_object lin3e331_unit lin3e573_order lin3e715_saved lin3e729_row.
Local Opaque lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend lin3e257_div.token rowPrice lin3e271_full.train_cost
 lin3e93_sweep.p4 lin3e554_source.initialUpper lin3e653_start.horizonX lin3e671_law.rootDate lin3e93_sweep.vtrain lin3e566_law.thirdValue rowFund
 lin3e653_start.horizonY lin3e565_tail.thirdLength.
Lemma original_prices d r x :
 plainRow d r -> 0<x -> (dM d<=AP (dP d))%Z ->
 rowFund d r (x-1) -> pricesFit d r x (x/2).
Proof.
 intros D X M F. pose proof (proj2 (price_bounds _ _ _ F)) as T.
 pose proof (proj1 D) as [Lv [_ [Pos _]]]. set (v:=x-1) in *.
 change (valueAt d r v (v/2)<=dM d)%Z in T.
 pose proof (Nat.div_mod x 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
 pose proof (Nat.div_mod v 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
 assert (B:x/2<=v /\ x/2<=S (v/2)) by (unfold v in *;lia).
 replace x with (S v) at 1 by (unfold v;lia).
 apply tags_before;[exact D|lia|].
 intros i I. exact (Z.le_trans _ _ _ (mark_order d r v i v (v/2) Lv Pos ltac:(lia)
    ltac:(lia) (le_n _) ltac:(lia)) (Z.le_trans _ _ _ T M)).
Qed.
End lin3e735_train.

Module lin3e766_base.
Import lin3e221_loop lin3r_rules lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay lin3e642_call
 lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e650_root
 lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock
 lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner lin3e653_site lin3e617_path lin3e766_view lin3e766_roll.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow.
Definition thirdRuns k T :=
 retryRow (desc (thirdData k 0)) (base (thirdData k 0)) (horizonY k) (thirdLength (horizonX k)) T.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Theorem third_retry n R c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 6<=k -> lowerTests retryTest k ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (thirdRuns k R) dst.
Proof.
 intros k x y K Pay Start.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 pose proof (root_limit n x K X) as V.
 pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as W.
 change (visits_left (k-6)<=thirdLength y) in W. pose proof (left_enough (k-6)).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (k-6)<=(y-9)/4) in W;lia).
 set (d:=desc (thirdData k 0)). set (r:=base (thirdData k 0)).
 assert (F:forall i,thirdDate (thirdLength y)<=i<y -> rowFund d r i).
 { intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   pose proof (proj1 (proj2 Y)). exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)). }
 destruct (return_caller n (prefix1 k) d r y (profile k 0) (amount k 0) R [] c Z0 (third_limit n x y K X Y) F Start)
    as (v & z & Path & S0 & Row).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 assert (Walk:walkingVisits (dP d) (rowIn d r) (thirdLength x) (callerState n (prefix1 k) d r)).
 { refine (walking_clock n ([]++[(secondD k,initialUpper k)]) _ _ _ x K X _ D).
   change (thirdDate (thirdLength x)<=x). exact (proj1 (third_tail x ltac:(lia))). }
 assert (OK:readyRow d r 2 y (thirdLength x) /\ retryTest d r 2 (thirdLength x) y).
 { change (readyRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 y (thirdLength x) /\
    retryTest (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 (thirdLength x) y).
   rewrite (start_regular k x ltac:(lia) X). exact (conj (ready_third k x y K X Y) Pay). }
 assert (Stop:priceStop d r (thirdLength x) y).
 { change (priceStop (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (thirdLength x) y).
   rewrite (start_regular k x ltac:(lia) X). exact (limit_spec _ _ _). }
 destruct (retry_row _ d r 2 y (thirdLength x) R z v [] (clock_flexible _ _ _ _) Walk
    Z0 Stop (proj1 OK) (proj2 OK) S0 Row) as (mid & Run & Out).
 change (callerState n (prefix1 k) d r (thirdRuns k R) (thirdLength x) [] mid) in Out.
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(lia) V
    (fun i I=>regular_paid3 k x i ltac:(lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
End lin3e766_base.

Module lin3e767_four.
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e642_pay lin3e642_call
 lin3e565_seed lin3e644_transfer lin3e647_price lin3e641_seed lin3e565_tail lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e650_pair
 lin3e648_initial lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e653_site lin3e766_view lin3e766_roll
 lin3e766_base.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow.
Definition thirdStart n R :=
 let k:=level n in
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength (horizonY k)) [].
End lin3e767_four.

Module lin3e767_paid.
Import lin3e565_tail lin3e572_real lin3e572_depth lin3e653_start lin3e767_resume lin3e767_fund.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e695_turn.firstTest lin3e766_roll.retryTest.
Definition paidThird k R :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 afterPaid d r y (thirdLength (horizonX k)) (slotFee d r y) R.
End lin3e767_paid.

Module lin3e768_choose.
Import String lin3e41_tow lin3e570_row lin3e565_tail lin3e41_fin lin3e653_start lin3e671_return lin3e766_roll lin3e766_base lin3e767_paid lin3e566_law
 lin3e227_upper.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e729_inner.beforeTwo horizonY horizonX rowPrice tollL.
Definition missing m y (x t:Z) :=
 andb (andb (Nat.ltb y m) (Nat.eqb (y mod 2) 0)) (Z.ltb x t).
Lemma missing_iff d r i m y :
 missing m y (rowPrice d r y) (tollL (dP d))=false <-> retryTest d r i m y.
Proof.
 unfold missing,retryTest. rewrite !Bool.andb_false_iff,Nat.ltb_ge,Nat.eqb_neq,Z.ltb_ge.
 pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). lia.
Qed.
Definition extra k :=
 let d:=d4K k 0 0 0 in let y:=horizonY k in
 missing (thirdLength (horizonX k)) y (rowPrice d (thirdValue k 0) y) (tollL (dP d)).
Definition needsCarry k := Nat.eqb (horizonY k mod 4) 0.
Lemma test_old k : extra k=false <-> lowerTests retryTest k.
Proof. exact (missing_iff (d4K k 0 0 0) (thirdValue k 0) 2 (thirdLength (horizonX k)) (horizonY k)). Qed.
End lin3e768_choose.

Module lin3e772_ready.
Import lin3e36_deb lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e582_route lin3e575_gate.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e570_row.rowPrice.
Theorem margin_ready n Y :
 0<=Y -> 15*Y+15<=44*4^Z.of_nat n ->
 acceptsFrozen n Y -> childReady n Y.
Proof.
 intros B T [w W]. apply (lin3x71_child.all_edge n w w 0 Y B); [lia|]. unfold lin3e580_sound.allGate,lin3e273_merge.gate. rewrite W, orb_true_r. reflexivity.
Qed.
End lin3e772_ready.

Module lin3e769_ready.
Import lin3e36_deb lin3e229_hit lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e582_route lin3e575_gate.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e570_row.rowPrice.
Definition slotReady P x g := childReady (2*S P+2) (hitValue P x (Z.of_N g)).
Theorem room_ready n Y :
 0<=Y -> 8*Y+8<=23*4^Z.of_nat n ->
 acceptsFrozen n Y -> childReady n Y.
Proof.
 intros B T. apply (lin3e772_ready.margin_ready n Y B). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n)). lia.
Qed.
End lin3e769_ready.

Module lin3e769_test.
Import String lin3e221_loop lin3e729_inner lin3e41_tow lin3e570_row lin3e642_pay lin3e572_real lin3e565_seed lin3e565_tail lin3e641_early
 lin3e572_depth lin3e41_fin lin3e597_fund lin3e653_start lin3e767_four lin3e766_base lin3e566_law lin3e767_shift lin3e768_choose lin3e768_test.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount beforeTwo horizonY horizonX rowPrice lin3e227_upper.tollL.
Definition slotTest P x (both:bool) :=
 let X:=(4^Z.of_nat P)%Z in
 let D:=(12*Z.of_nat P+16+4*x)%Z in
 Datatypes.orb (andb (Z.ltb (16*X+100) (4*x)) (Z.leb D (22*X)))
     (andb (negb both) (andb (Z.leb 0 x) (Z.leb D (6*X)))).
Definition bandCheck k :=
 let d:=d4K k 0 0 0 in let y:=horizonY k in
 if extra k then slotTest (dP d) (rowPrice d (thirdValue k 0) y) (needsCarry k) else true.
End lin3e769_test.

Module lin3e771_resume.
Import lin3e41_tow lin3e570_row lin3e20_zone lin3e766_roll lin3e768_pass.
Local Opaque lin3e227_upper.tollL lin3e9_unit.KR lin3e573_order.valueAt lin3e594_prefix.passGaps rowIn lin3e9_unit.AP rowPrice backGap
 lin3e525_tick.further.
Definition afterExtra d r u m g U :=
 let P:=dP d in
 afterPasses d r (S u) (u/2) m (runsZ P [([backGap P (rowPrice d r u) g],None,None)] U).
End lin3e771_resume.

Module lin3e772_test.
Import String lin3e41_tow lin3e570_row lin3e41_fin lin3e40_w4 lin3e647_price lin3e653_find lin3e653_start lin3e695_turn lin3e729_row lin3e729_ready
 lin3e566_law lin3e768_choose lin3e9_inv.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e729_inner.beforeTwo horizonY horizonX rowPrice lin3e227_upper.tollL.
Definition excessPrice k := rowPrice (d4K k 0 0 0) (thirdValue k 0) (horizonY k).
Local Transparent rowPrice.
Lemma mark_price d r u : markedFrom d r u ->
 (rowPrice d r u mod mZ (dh d)=dc d)%Z.
Proof. intro H. unfold rowPrice. exact (H u _ (le_n _) (le_n _)). Qed.
Local Opaque rowPrice.
Lemma limit_mark d r i u m :
 readyRow d r i u m -> priceStop d r m u -> u<m ->
 (0<=rowPrice d r u /\ rowPrice d r u mod mZ (dh d)=dc d)%Z.
Proof.
 intros OK Stop J. destruct (OK J) as (_ & _ & (_ & _ & Low & _) & _ & _ & Dig).
 split;[destruct (proj1 (proj2 Stop));lia|exact (mark_price _ _ _ Dig)].
Qed.
Lemma excess_mark k :
 6<=k -> extra k=true ->
 (0<=excessPrice k /\ excessPrice k mod mZ (k+9)=c4h k)%Z.
Proof.
 intros K E. unfold extra,missing in E. cbv zeta in E.
 rewrite !Bool.andb_true_iff,Nat.ltb_lt in E. destruct E as [[J _] _].
 assert (H:dh (d4K k 0 0 0)=k+9) by reflexivity.
 assert (C:dc (d4K k 0 0 0)=c4h k) by reflexivity.
 unfold excessPrice. rewrite <-H,<-C.
 exact (limit_mark _ _ _ _ _ (ready_third k _ _ K (computed_second k K) (computed_third k K))
    (limit_spec _ _ _) J).
Qed.
End lin3e772_test.

Module lin3e774_paid.
Import lin3e221_loop lin3r_rules lin3e227_upper lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay
 lin3e642_call lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source
 lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock
 lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner lin3e617_path lin3e767_fund lin3e767_paid lin3e774_inside lin3e774_single lin3e774_fund.
Local Opaque profile amount lin3e695_turn.firstTest lin3e766_roll.retryTest.
Definition trainSingle k :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 y<thirdLength (horizonX k) /\ y=S (thirdDate (thirdLength y)) /\
 trainPrice d (rowPrice d r y).
Theorem one_train n R c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 6<=k -> trainSingle k ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (paidThird k R) dst.
Proof.
 intros k x y K (J & Phase & Band) Start.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 pose proof (root_limit n x K X) as V.
 pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as W.
 change (visits_left (k-6)<=thirdLength y) in W. pose proof (left_enough (k-6)).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (k-6)<=(y-9)/4) in W;lia).
 set (d:=desc (thirdData k 0)). set (r:=base (thirdData k 0)).
 assert (F:forall i,thirdDate (thirdLength y)<=i<y -> rowFund d r i).
 { intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   pose proof (proj1 (proj2 Y)). exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)). }
 destruct (return_caller n (prefix1 k) d r y (profile k 0) (amount k 0) R [] c Z0 (third_limit n x y K X Y) F Start)
    as (v & z & Path & S0 & Row).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 assert (Walk:walkingVisits (dP d) (rowIn d r) (thirdLength x) (callerState n (prefix1 k) d r)).
 { refine (walking_clock n ([]++[(secondD k,initialUpper k)]) _ _ _ x K X _ D).
   change (thirdDate (thirdLength x)<=x). exact (proj1 (third_tail x ltac:(lia))). }
 assert (OK:readyRow d r 2 y (thirdLength x)).
 { change (readyRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 y (thirdLength x)).
   rewrite (start_regular k x ltac:(lia) X). exact (ready_third k x y K X Y). }
 assert (Stop:priceStop d r (thirdLength x) y).
 { change (priceStop (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (thirdLength x) y).
   rewrite (start_regular k x ltac:(lia) X). exact (limit_spec _ _ _). }
 fold d r y x in J,Phase,Band.
 assert (Price:(dM d<rowPrice d r y<tollL (dP d))%Z).
 { split.
   - destruct (proj1 (proj2 Stop));[lia|assumption].
   - destruct (OK J) as (V0 & _ & (_ & _ & _ & _ & Cost & _) & _).
     exact (Z.le_lt_trans _ _ _ (proj1 (train_limits _ _ (proj1 (proj2 V0)) Band)) Cost). }
 destruct Row as (Pres & View & Tail). rewrite (phase_one d r y Phase) in View.
 destruct (train_single _ d r 2 y (thirdLength x) z R v _ _ (clock_flexible _ _ _ _) Walk
    J OK Price Band (train_room k x y K X Y Phase Band) S0 Pres View) as (mid & Run & Out).
 rewrite Tail in Out.
 change (callerState n (prefix1 k) d r (paidThird k R) (thirdLength x) [] mid) in Out.
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(lia) V
    (fun i I=>regular_paid3 k x i ltac:(lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
End lin3e774_paid.

Module lin3e775_choice.
Import String lin3e38_lvl lin3e768_choose lin3e772_index lin3e772_test lin3e774_residue.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e729_inner.beforeTwo lin3e653_start.horizonY lin3e653_start.horizonX lin3e570_row.rowPrice
 lin3e227_upper.tollL chargeAt scale PL.
Definition takeShort k :=
 andb (extra k) (Z.ltb (352*scale (PL k 3)) (15*chargeAt (PL k 3) (excessPrice k))).
End lin3e775_choice.

Module lin3f27_fold.
Import Individual62 lin3e20_zone lin3e41_tow lin3e257_budget lin3f27_link.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX
 lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition rowD := (ldat*Z*nat*nat*lin3e257_budget.fields)%type.
Fixpoint rowsRuns (ws:list rowD) T :=
 match ws with []=>T | (d,r,u,m,v)::ws'=>rowRuns d r u m v (rowsRuns ws' T) end.
Fixpoint rowsMg (mg:Z) (ws:list rowD) : Z :=
 match ws with []=>mg | (_,_,_,_,v)::ws'=>rowsMg (mg+botMg v)%Z ws' end.
Fixpoint rowsGrow (ws:list rowD) :=
 match ws with []=>0 | (d,r,u,m,_)::ws'=>rowGrow d r u m+rowsGrow ws' end.
Fixpoint liftP n P := match n with 0=>P | S a=>liftP a (Pnx P) end.
Lemma botMg_bound v : (1<=botMg v<=2)%Z.
Proof. destruct v as [[[n G] [a|]] [b|]];cbn;lia. Qed.
End lin3f27_fold.

Module lin3i39_rows.
Import Individual62 lin3f27_link.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Definition entryFront (b:bool) := if b then F1 else FE.
End lin3i39_rows.

Module lin3f34_rows.
Import Individual62 lin3e41_tow lin3e227_upper lin3e570_row lin3e257_budget lin3e584_row lin3e584_plan lin3e653_site lin3e653_find lin3e729_caller
 lin3e732_parent lin3e766_roll lin3e766_view lin3e766_base lin3e767_walk lin3e767_resume lin3e767_paid lin3e768_pass lin3e771_resume lin3e572_depth
 lin3e572_real lin3e570_slots lin3e565_seed lin3e565_tail lin3e653_start lin3e767_fund lin3e765_back lin3f27_link lin3f27_fold.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition normalOK d r u m := m<=u \/ (tollL (dP d)<=rowPrice d r u)%Z.
Lemma returned_runs d r u m v T :
 normalOK d r u m -> returnedRuns d r u m v T=rowRuns d r u m v T.
Proof.
 intro H. unfold returnedRuns,rowRuns. cbv zeta.
 destruct (andb (u <? m) (rowPrice d r u <? tollL (dP d))%Z) eqn:E;[|reflexivity].
 apply andb_prop in E. destruct E as [A B]. apply Nat.ltb_lt in A. apply Z.ltb_lt in B.
 unfold normalOK in H. lia.
Qed.
Definition rowOf d r u m : rowD := (d,r,u,m,returnFields d r u).
Lemma retry_one d r u m T :
 normalOK d r u m -> retryRow d r u m T=rowsRuns [rowOf d r u m] T.
Proof. intro H. unfold retryRow. rewrite (returned_runs _ _ _ _ _ _ H). reflexivity. Qed.
Definition thirdRow k :=
 rowOf (desc (thirdData k 0)) (base (thirdData k 0)) (horizonY k) (thirdLength (horizonX k)).
Definition fourthRow k :=
 rowOf (profile k 0) (amount k 0) (fourthAge k) (thirdLength (horizonY k)).
Definition extraFourth k :=
 rowOf (profile k 0) (amount k 0) (fourthAge k) (S (thirdLength (horizonY k))).
Definition ordRow k i :=
 let d:=profile k (S i) in let r:=amount k (S i) in let m:=indexAge k i in
 rowOf d r (limitAt d r m) m.
Definition behindRows k z := List.map (ordRow k) (List.seq 0 z).
Definition paidFields P x g : fields :=
 match spentSlot P x g with
 | (G::_,a,b) => (0,G,a,b)
 | ([],a,b) => (0,0%N,a,b)
 end.
Definition extraFields P x g : fields := (0,backGap P x g,@None N,@None N).
Lemma half_even u : u mod 2=0 -> S u/2=u/2.
Proof.
 intro E. pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.div_mod (S u) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)). lia.
Qed.
Lemma paid_row d r u m g T :
 u mod 2=0 ->
 afterPaid d r u m g T=rowRuns d r (S u) m (paidFields (dP d) (rowPrice d r u) g) T.
Proof. intro E. unfold afterPaid,rowRuns. cbv zeta. rewrite (half_even u E). reflexivity. Qed.
Lemma extra_row d r u m g T :
 u mod 2=0 ->
 afterExtra d r u m g T=rowRuns d r (S u) m (extraFields (dP d) (rowPrice d r u) g) T.
Proof. intro E. unfold afterExtra,rowRuns. cbv zeta. rewrite (half_even u E). reflexivity. Qed.
Definition paidRow k : rowD :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 (d,r,S y,thirdLength (horizonX k),paidFields (dP d) (rowPrice d r y) (slotFee d r y)).
Definition extraRow k : rowD :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 (d,r,S y,thirdLength (horizonX k),
  extraFields (dP d) (rowPrice d r y) (feeAt d r (thirdDate (thirdLength y)))).
Lemma paid_third_rows k T : horizonY k mod 2=0 -> paidThird k T=rowsRuns [paidRow k] T.
Proof. intro E. exact (paid_row _ _ _ _ _ T E). Qed.
End lin3f34_rows.

Module lin3f34_entry.
Import lin3e41_tow lin3e584_row lin3e653_start lin3e20_zone lin3e768_choose lin3e769_test lin3e775_choice lin3e767_paid lin3f27_fold lin3f34_rows.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX lin3e93_sweep.p4
 lin3e111_marg.BQ.
Definition rearRows k z : list rowD :=
 let tail:=behindRows k z in
 if lin3e768_choose.extra k then
   if takeShort k then []
   else if needsCarry k then (if bandCheck k then [] else extraRow k::extraFourth k::tail)
   else paidRow k::fourthRow k::tail
 else thirdRow k::fourthRow k::tail.
End lin3f34_entry.

Module lin3f58_third.
Import lin3e565_tail lin3e41_tow lin3e38_lvl lin3e570_row lin3e566_law lin3e41_fin lin3e572_real lin3e653_start lin3e597_fund lin3f34_rows.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e699_guard.lastTurn
 lin3e671_law.rootDate lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk
 lin3e93_sweep.vend lin3e659_bound.wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund lin3e729_caller.returnFields.
Lemma third_funded k i :
 6<=k -> i<horizonY k -> rowFund (d4K k 0 0 0) (thirdValue k 0) i.
Proof.
 intros K I. pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 pose proof (proj1 (proj2 Y)).
 exact (proj2 (fund_regular k _ _ i ltac:(lia) X Y ltac:(lia)) I).
Qed.
Lemma third_row_eq k :
 6<=k -> thirdRow k=rowOf (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k)).
Proof.
 intro K. unfold thirdRow,thirdData. cbn [lin3e572_depth.desc lin3e572_depth.base].
 rewrite (start_regular k _ ltac:(lia) (computed_second k K)). reflexivity.
Qed.
End lin3f58_third.

Module lin3i49_rows.
Import lin3e41_tow lin3e227_upper lin3e671_law lin3e223_place lin3e38_lvl lin3e437_six lin3e554_source lin3e20_zone lin3e584_row lin3e570_row
 lin3e725_tag lin3e41_fin lin3f58_third lin3e735_plain lin3e653_site lin3e653_find lin3e653_start lin3e566_law lin3e641_begin lin3e570_block
 lin3e722_price.
Local Opaque lin3e27_geo.lam2 initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ
 horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker
 lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront
 lin3f27_link.botMg limitAt fourthAge.
Section Rows.
Lemma dp2 k : dP (secondD k)=Pnx (upperP k).
Proof. reflexivity. Qed.
End Rows.
End lin3i49_rows.

Module lin3f26_base.
Import Individual62 lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e40_l3 lin3e437_six lin3e554_source lin3e596_link lin3e653_start
 lin3e570_row lin3e570_block lin3e725_tag lin3e722_price.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker horizonX initialUpper lin3e93_sweep.p4
 lin3e111_marg.BQ.
Lemma second_early k i :
 7<=k -> 1<=i -> i<horizonX k ->
 earlyPrice (Pnx (upperP k)) (rowPrice (secondD k) (initialUpper k) i).
Proof.
 intros K I U.
 pose proof (regular_paid3 k _ i ltac:(lia) (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) U) as F.
 destruct (price_bounds _ _ _ F) as [L M].
 assert (B:(4*dM (secondD k)<=4^Z.of_nat (Pnx (upperP k)))%Z).
 { change (4*M3K k<=4^Z.of_nat (PL k 2))%Z. unfold M3K.
   pose proof (Nat2Z.is_nonneg (PL k 2)). lia. }
 split;[exact L|]. split;[lia|].
 exact (plain_digit _ _ i (i/2) (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K))
   ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
End lin3f26_base.

Module lin3f26_older.
Import lin3e716_iter lin3e437_six lin3e554_source lin3e727_rewind.
Local Opaque lin3e699_pin.measured lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker
 lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
Lemma second_saved_le k u m t :
 second_guards k u m t -> savedCount (secondD k) (initialUpper k) u m t<=m.
Proof.
 induction t as [|t IH];intro Can;[exact (le_n _)|].
 pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V.
 specialize (IH (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia.
Qed.
End lin3f26_older.

Module lin3i38_kept.
Import Individual62 lin3r_rules lin3e20_zone lin3e34_tr lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick
 lin3e569_track lin3e570_row lin3e582_flow lin3e583_pass lin3e583_block lin3e594_prefix lin3e662_split lin3e664_solid lin3e664_prefix lin3e665_align
 lin3e666_tail lin3e674_clock lin3e675_zero lin3e659_bound lin3e716_rear lin3e716_turn lin3e716_iter lin3e729_slots lin3f27_link lin3f27_fold
 lin3e663_drift lin3e695_drop lin3e695_turn lin3e570_quiet.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation fromV := lin3i36_visit.fromV.
Local Notation rapid := lin3e318_three.rapid.
Theorem present_kept d r u z R : present d r u z ->
 kept d r u (u/2) R z (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intro Z0.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 Z0)) as (G & a & b & t & E & _). subst z.
 assert (Y:intact d r u (u/2)).
 { destruct Z0 as (((rs & G0 & a0 & b0 & t0 & Eq & Solid & W & _) & _) & _).
   pose proof (f_equal (@visible) Eq) as B. rewrite !visible_row in B.
   inversion B as [[Len]]. unfold rowList,lin3e530_ledger.ledger in Len. rewrite length_map,length_seq in Len.
   change (u/2=length rs) in Len. unfold intact,saved. rewrite Len,<-W. exact Solid. }
 split;[exact Y|].
 pose proof (cut_runs d r u (u/2) G a b t R (le_n _)) as Cr. cbv zeta in Cr.
 rewrite (lin3h93_rows.remainder_at d r u (u/2) G a b t R (length (rowList d r u))) in Cr.
 unfold rowList in Cr. rewrite Cr. rewrite visible_row. cbn [List.tl runsZ lvOf runsA runsB].
 unfold remainderAt. rewrite skipn_all2;[reflexivity|].
 unfold passGaps,saved,lin3e530_ledger.ledger,lin3e11_inv.gapsOf. rewrite !length_map,length_seq. apply le_n.
Qed.
Theorem run_keptP A d r u m R z c B b t :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) b A ->
 viable d r -> rapid d -> linedUp d ->
 (forall a,canKeep d r (u+a) (savedCount d r u m a)) ->
 A R u z c -> kept d r u m R z B -> u+S t<=b ->
 exists T post dst,c -[tm]->+ dst /\ A T (u+S t) post dst /\
 kept d r (u+S t) (wideMarker d r (u+t)) T post (rearAfter d r u m (S t) B).
Proof.
 intros Flex Walk V Rap L Next H Old E.
 destruct (run_kept A d r u m R z c B b t Flex Walk V Rap L Next H Old ltac:(lia)) as (T & w & y & Run & At & I).
 destruct (Next t) as (M & J & F & D & P).
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L P I M J F D) as (Y & pre & T1 & post & Eq & Act & End).
 rewrite Nat.add_succ_r in E |- *.
 destruct (Walk Y _ _ _ _ _ E (Flex _ _ _ _ _ _ At Eq) Act) as (dst & U & Done).
 exists T1,post,dst. split;[|exact (conj Done End)].
 exact (evstep_progress_trans _ _ _ _ Run U).
Qed.
Lemma kept_word d r u m sc T post v X :
 u<=m -> kept d r m sc T post (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) v X)) ->
 sc=savedCount d r u (u/2) (m-u) -> runsZ (dP d) post T=rowRuns d r u m v X.
Proof.
 intros L [_ E] S. rewrite E. apply lin3h93_rows.full_rowsE;[reflexivity|lia|exact S].
Qed.
Theorem cut_loopK A d r i g m u R z c :
 visitsV (dP d) g m A -> (forall v,u<=v<m -> g v=rowIn d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r u -> u<m ->
 fitsRow d r u (u/2) -> forced d r u -> markedFrom d r u ->
 A R u z c -> present d r u z ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (List.tl z) R))).
Proof.
 intros V Eg Vi L Ra Li Du Hm Fit Fo Mk Start Z0.
 destruct (lin3i36_visit.visits_from _ _ _ _ _ u Eg V) as (F & _ & Walk).
 pose proof (keep_later d r u (u/2) i Vi L Ra Du (Nat.Div0.div_le_upper_bound u 2 u ltac:(clear;lia)) Fit Fo Mk) as Next.
 remember (m-u-1) as t eqn:Et. assert (Em:m=u+S t) by lia. subst m.
 destruct (run_keptP (fromV A u) d r u (u/2) R z c _ (u+S t) t F Walk Vi Ra Li Next (conj (le_n _) Start)
   (present_kept d r u z R Z0) (le_n _)) as (T & post & dst & Run & [_ End] & Kp).
 exists T,post,dst. split;[exact Run|]. split;[exact End|].
 replace (u+S t-1) with (u+t) by lia. replace (u+S t-u) with (S t) by lia. exact Kp.
Qed.
Fixpoint riseAt d r (v:lin3e257_budget.fields) (h q:nat) : lin3e257_budget.fields :=
 match q with 0 => v | S j => riseAt d r (lin3e257_budget.localNext d (rowIn d r h) v) (S h) j end.
Definition cutFields d r h q : lin3e257_budget.fields :=
 riseAt d r (thirdDate h/2,lin3e566_stream.rowGap d r h,None,None) (thirdDate h) q.
Lemma risesK d r h G z q a p :
 q<=3 -> (forall u,h<=u<h+q -> rowFund d r u) ->
 present d r h z -> visible z=(h/2,G,None,None) ->
 exists w,routeActions (dP d) (rowIn d r) h q a p z a p w /\ present d r (h+q) w /\ List.tl w=List.tl z /\
  visible w=riseAt d r (h/2,G,None,None) h q.
Proof.
 intros Hq F A E.
 destruct q as [|q].
 { exists z. rewrite Nat.add_0_r. split;[repeat split;reflexivity|exact (conj A (conj eq_refl E))]. }
 destruct (row_quiet _ _ _ _ (F h ltac:(lia)) A ltac:(rewrite E;discriminate)) as (w & W & B & T & J).
 rewrite E in J.
 destruct q as [|q].
 { exists w. replace (h+1) with (S h) by lia. split;[|exact (conj B (conj T J))].
   exists a,p,w. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ W))|repeat split;reflexivity]. }
 destruct (row_quiet _ _ _ _ (F (S h) ltac:(lia)) B ltac:(rewrite J;discriminate)) as (v & V & C & U & K).
 rewrite J in K.
 destruct q as [|q].
 { exists v. replace (h+2) with (S (S h)) by lia. split;[|split;[exact C|split;[rewrite U;exact T|exact K]]].
   exists a,p,w. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ W))|].
   exists a,p,v. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V))|repeat split;reflexivity]. }
 destruct (row_quiet _ _ _ _ (F (S (S h)) ltac:(lia)) C ltac:(rewrite K;discriminate)) as (y & Y & D & X & L).
 rewrite K in L.
 assert (q=0) by lia. subst q.
 exists y. replace (h+3) with (S (S (S h))) by lia. split;[|split;[exact D|split;[rewrite X,U;exact T|exact L]]].
 exists a,p,w. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ W))|].
 exists a,p,v. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V))|].
 exists a,p,y. split;[exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ Y))|repeat split;reflexivity].
Qed.
Theorem cut_rowK A d r i m h q R t c :
 let u:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) m A ->
 q<=3 -> (forall v,thirdDate h<=v<u -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r u -> u<m ->
 fitsRow d r u (u/2) -> forced d r u -> markedFrom d r u ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) (cutFields d r h q) (runsZ (Pnx (dP d)) t R))).
Proof.
 intros u V Hq Fu Vi L Ra Li Du Hm Fit Fo Mk (z & O & Start).
 destruct O as (Pz & Ez & Et).
 destruct (risesK d r (thirdDate h) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold u in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R u w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|].
     unfold u. rewrite Nat.add_0_r. exact Start.
   - destruct (proj1 (proj2 V) R (thirdDate h) z c (S q) false 0 w ltac:(fold u;lia) ltac:(lia) Start Act) as (c1 & Run & Next).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Next]. }
 destruct Mid as (c1 & Run1 & Start1).
 destruct (cut_loopK A d r i (rowIn d r) m u R w c1 V (fun v _=>eq_refl) Vi L Ra Li Du Hm Fit Fo Mk Start1 Pw)
   as (T & post & dst & Run2 & End & Kp).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 rewrite Vw,Tw,Et in Kp. exact Kp.
Qed.
Fixpoint topP (P:nat) (l:list (ldat*Z)) : nat :=
 match l with [] => P | (d,r)::l' => topP (Pnx (dP d)) l' end.
Lemma rear_last d r u h m B :
 u<m -> putRear d r m (wideMarker d r (m-1)) (rearAfter d r u h (m-u) B)=rearAfter d r u h (S m-u) B.
Proof.
 intro L. replace (S m-u) with (S (m-u)) by lia. remember (m-u) as j eqn:E. destruct j as [|j];[exfalso;lia|].
 change (rearAfter d r u h (S (S j)) B) with (putRear d r (u+S j) (savedCount d r u h (S j)) (rearAfter d r u h (S j) B)).
 cbn [savedCount]. replace (u+S j) with m by lia. replace (u+j) with (m-1) by lia. reflexivity.
Qed.
Lemma keep_last d r u h m :
 u<m -> (forall a,canKeep d r (u+a) (savedCount d r u h a)) -> canKeep d r m (wideMarker d r (m-1)).
Proof.
 intros L N. pose proof (N (m-u)) as X. remember (m-u) as j eqn:E. destruct j as [|j];[exfalso;lia|].
 cbn [savedCount] in X. replace (u+S j) with m in X by lia. replace (u+j) with (m-1) in X by lia. exact X.
Qed.
End lin3i38_kept.

Module lin3x93_return.
Import lin3e9_unit lin3e27_merge lin3e27_law lin3e38_lvk lin3e34_tr lin3e227_room lin3e229_hit lin3e237_value lin3e42_fast lin3e257_div lin3e16_child
 lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep lin3e274_return.
Local Open Scope Z_scope.
Lemma big_q q : (20<=q)%nat -> 1000*(Z.of_nat q+2)<=4^Z.of_nat q.
Proof.
 intro H. pose proof (lin3e38_lvk.p4_lin (q-10) ltac:(lia)) as E.
 replace (Z.of_nat q) with (Z.of_nat (q-10)+10) at 2 by lia.
 rewrite Z.pow_add_r by lia. change (4^10) with 1048576. lia.
Qed.
End lin3x93_return.
