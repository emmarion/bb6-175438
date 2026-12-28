(* 14 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e108_to_xv8_fall
 e15_to_e17_bval e20_to_xh4_ser e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge e311_to_e525_entry
 e318_to_i23_rows e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge
 e445_to_i49_final e450_to_xw2_fold e495_to_e498_short e53_to_e231_rear e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e702_to_xd9_head
 e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e89_to_e701_range e9_to_e16_pi exv_to_exv_law h17_to_x17_mark r2_to_r6_sym
 r_to_t_count.
From L3 Require lin3i20_start.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e726_cap.
Import lin3e664_prefix lin3e318_three lin3e437_six lin3e554_source lin3e725_tag.
Local Opaque initialUpper.
Lemma second_ready k : (6<=k)%nat -> viable (secondD k) (initialUpper k) /\ rapid (secondD k).
Proof. intro K. split;[exact (proj1 (plain_second k K))|apply middle_rapid;lia]. Qed.
End lin3e726_cap.

Module lin3i43_cut.
Import Znumtheory Zpow_facts lin3e27_geo lin3e41_tow.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation gainAt := lin3e555_order.gainAt.
Local Opaque lin3e573_order.valueAt.
Lemma mass_at (d:ldat) (r:Z) (u j:nat) : LvD d -> j<=u ->
 (vL (dlam d) (dkap d) (valueAt d r u j)=gainAt (dlam d) u j*vL (dlam d) (dkap d) r)%Z.
Proof. intros D J. exact (lin3e573_order.mass_mark d r u j D J). Qed.
Lemma toll_at (d:ldat) (r:Z) (u j:nat) (V:Z) :
 LvD d -> lin3e38_sz.RegSz (dP d) -> (2<=dlam d)%Z -> (dkap d<=dlam d*4^Z.of_nat (dP d))%Z -> j<=u ->
 vL (dlam d) (dkap d) r=V -> (16*(dlam d*4^Z.of_nat (dP d))<=gainAt (dlam d) u j*V)%Z ->
 (tollL (dP d)<=valueAt d r u j)%Z.
Proof.
 intros D R L A J E H. subst V.
 pose proof (Z.le_trans _ _ _ (lin3e698_toll.toll_bound (dP d) (dlam d) (dkap d) R L A) H) as C.
 rewrite <-(mass_at d r u j D J) in C. revert C. generalize (valueAt d r u j) (tollL (dP d)). intros a b C.
 unfold vL in C. nia.
Qed.
Lemma vl_mono l kap a b : (1<l)%Z -> (vL l kap a<=vL l kap b)%Z -> (a<=b)%Z.
Proof. unfold vL. intros L H. nia. Qed.
Import lin3e34_tr.
Section Rect.
Variables (d:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : lin3x17_row.rowRect d W x U K.
Lemma rect_base : vL (dlam d) (dkap d) (x 0)=W.
Proof.
 destruct R as (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0 (Nat.le_0_l _)) as M.
 unfold lin3h32_line.massG in M. rewrite M. change (Z.of_nat 0) with 0%Z. rewrite Z.pow_0_r. apply Z.mul_1_l.
Qed.
End Rect.
End lin3i43_cut.

Module lin3i12_two.
Import lin3e27_geo lin3e39_inst lin3e549_second lin3e549_normal lin3e554_source lin3e595_mass.
Local Opaque lam3.
Lemma second_start k : (6<=k)%nat -> vL lam3 (kap3K k) (initialUpper k)=basePrice k.
Proof.
 intro K. rewrite initial_mass by lia. unfold regularPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
End lin3i12_two.

Module lin3w11_rows.
Import lin3e41_tow lin3e9_unit lin3e27_geo lin3e39_inst lin3e227_upper lin3e437_six lin3e554_source lin3e584_row lin3e570_row lin3e687_link lin3e648_wide
 lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e305_room lin3e309_factors lin3e304_many lin3f61_toll lin3i23_rows lin3i46_rows
 lin3e566_law lin3w11_mass.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque initialUpper valueAt rowPrice lamT kapT base_power KU KL unitR cR tollL.
Definition topN k j : Z := (lamT (S j)-1)*cR j*base_power k.
Definition safeN k j h : Prop := 4097*(gainAt (lamT (S j)) h (h/2)*KU k j)<=1024*topN k j.
Definition highN k j u i : Prop := 16*(lamT (S j)*cR j*base_power k)<=gainAt (lamT (S j)) u i*KL k j.
Definition isRow k j d r : Prop :=
 LvD d /\ dlam d=lamT (S j) /\ dkap d=kapT k (S j) /\ dP d=PL k (S (S j)) /\ vL (dlam d) (dkap d) r=massR k j.
Theorem row_second k : (6<=k)%nat -> isRow k 0 (secondD k) (initialUpper k).
Proof.
 intro K. split;[exact (proj1 (proj1 (lin3e726_cap.second_ready k K)))|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exact (lin3i12_two.second_start k K).
Qed.
Theorem row_third k : (6<=k)%nat -> isRow k 1 (d4K k 0 0 0) (thirdValue k 0).
Proof.
 intro K. split;[exact (lvg4_K k ltac:(lia))|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exact (lin3f61_toll.third_start k K).
Qed.
Theorem row_profile k z : (4<=k)%nat -> (z+6<=k)%nat -> isRow k (S (S z)) (profile k z) (amount k z).
Proof.
 intros K Z0. pose proof (proj1 (profiles k z K ltac:(lia))) as D. split;[exact D|].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 rewrite (mass_profile k z K Z0).
 destruct (ready_all k z (k-z-6) ltac:(lia)) as (_ & _ & _ & W). exact (eq_sym W).
Qed.
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia. Qed.
Lemma scale_up (a b g V K0 U T:Z) : 0<=a -> 0<=U -> 0<=g -> V<=K0*U -> a*(g*K0)<=b*T -> a*(g*V)<=b*(T*U).
Proof.
 intros A U0 G HV H. apply (Z.le_trans _ (a*(g*(K0*U)))).
 - apply Z.mul_le_mono_nonneg_l;[exact A|]. apply Z.mul_le_mono_nonneg_l;assumption.
 - replace (a*(g*(K0*U))) with (a*(g*K0)*U) by ring. replace (b*(T*U)) with (b*T*U) by ring. apply Z.mul_le_mono_nonneg_r;assumption.
Qed.
Lemma mass_up k j g a b : (5<=k)%nat -> 0<=a -> 0<=g -> a*(g*KU k j)<=b*topN k j ->
 a*(g*massR k j)<=b*((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))).
Proof.
 intros K A G H. pose proof (proj2 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (scale_up a b g _ _ _ _ A (unitR_nn k j) G B H) as R. rewrite (size_unit k j).
 unfold topN in R. replace ((lamT (S j)-1)*(cR j*unitR k j*base_power k)) with ((lamT (S j)-1)*cR j*base_power k*unitR k j) by ring. exact R.
Qed.
Lemma size_ge k j : (4<=k)%nat -> (976<=PL k (S (S j)))%nat.
Proof. intro K. exact (proj1 (regPL k (S (S j)) ltac:(lia))). Qed.
Lemma size_pow n : (976<=n)%nat -> 65536*(Z.of_nat n+2)<4^Z.of_nat n.
Proof.
 intro N. induction N as [|n N IH];[vm_compute;reflexivity|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma top_room t X p : 1<=t -> 0<=p -> 65536*(p+2)<X -> 1024*(t*X)<4097*(t*((X-(12*p+16))/4+1)).
Proof.
 intros T P0 H. pose proof (Z.mul_succ_div_gt (X-(12*p+16)) 4 ltac:(lia)) as D.
 set (q:=(X-(12*p+16))/4) in *. clearbody q.
 replace (1024*(t*X)) with (t*(1024*X)) by ring. replace (4097*(t*(q+1))) with (t*(4097*(q+1))) by ring.
 apply Z.mul_lt_mono_pos_l;lia.
Qed.
Lemma safe_core k j h : (5<=k)%nat -> safeN k j h -> gainAt (lamT (S j)) h (h/2)*massR k j<threshold k (S j).
Proof.
 intros K S0. pose proof (lamT_ge (S j)) as L.
 pose proof (mass_up k j _ 4097 1024 K ltac:(lia) (gain_nn _ h (h/2) L) S0) as M.
 pose proof (top_room (lamT (S j)-1) _ (Z.of_nat (PL k (S (S j)))) ltac:(lia) (Nat2Z.is_nonneg _) (size_pow _ (size_ge k j (PeanoNat.Nat.lt_le_incl 4 _ K)))) as R.
 pose proof (kap_all k (S j) ltac:(lia)) as Kp. unfold threshold,vL. cbv zeta.
 revert M R Kp. generalize (gainAt (lamT (S j)) h (h/2)*massR k j) ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j))))
  ((lamT (S j)-1)*((4^Z.of_nat (PL k (S (S j)))-(12*Z.of_nat (PL k (S (S j)))+16))/4+1)) (kapT k (S j)). clear. intros. lia.
Qed.
Lemma mass_low k j u i a : (5<=k)%nat -> a*(lamT (S j)*cR j*base_power k)<=gainAt (lamT (S j)) u i*KL k j ->
 a*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=gainAt (lamT (S j)) u i*massR k j.
Proof.
 intros K H. pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i (lamT_ge (S j))) as G. rewrite (size_unit k j).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C. refine (Z.le_trans _ _ _ _ A).
 replace (gainAt (lamT (S j)) u i*(KL k j*unitR k j)) with (gainAt (lamT (S j)) u i*KL k j*unitR k j) by ring.
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) C). ring.
Qed.
Theorem row_high k j d r u i : (6<=k)%nat -> isRow k j d r -> (i<=u)%nat -> highN k j u i -> tollL (dP d)<=valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. apply (lin3i43_cut.toll_at d r u i (massR k j) D).
 - rewrite Ep. exact (regPL k _ ltac:(lia)).
 - rewrite El. exact (lamT_ge _).
 - rewrite El,Ek,Ep. exact (lin3i23_rows.all_constant k (S j) ltac:(lia)).
 - exact I.
 - exact Em.
 - rewrite El,Ep. exact (mass_low k j u i 16 ltac:(lia) H).
Qed.
Lemma half_le u : (u/2<=u)%nat. Proof. apply Nat.div_le_upper_bound;lia. Qed.
Theorem row_paid k j d r u : (6<=k)%nat -> isRow k j d r -> highN k j u (u/2) -> tollL (dP d)<=rowPrice d r u.
Proof. intros K R H. exact (row_high k j d r u (u/2) K R (half_le u) H). Qed.
End lin3w11_rows.

Module lin3w13_rootg.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e546_gate lin3e555_order
 lin3e573_order lin3e669_origin lin3e9_unit lin3e671_law lin3e548_cut lin3i04_start lin3e550_scale lin3e547_product lin3e309_factors lin3e305_room
 lin3e504_band lin3e92_inv lin3e38_fin.
Local Transparent base_power pK root_power.
Lemma start_form k : startMass k=68317413375*due k 0%nat+kap2K k. Proof. reflexivity. Qed.
Lemma limit_form k : limitMass k=68317413375*M2K k+kap2K k. Proof. reflexivity. Qed.
Lemma m2_form k : M2K k=(4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4. Proof. reflexivity. Qed.
Lemma rp_form k : root_power k=4^Z.of_nat (upperP k). Proof. reflexivity. Qed.
Lemma bp_form k : base_power k=2^pK k. Proof. reflexivity. Qed.
Lemma cap_form k y : vL lam2 (kap2K k) y=68317413375*y+kap2K k. Proof. reflexivity. Qed.
Lemma cap_row k y : capital (lowD k 3) y=68317413375*y+kap2K k. Proof. reflexivity. Qed.
Lemma lam_row k : dlam (lowD k 3)=lam2. Proof. reflexivity. Qed.
Lemma dp_row k : dP (lowD k 3)=upperP k. Proof. reflexivity. Qed.
Lemma mass_row k : capital (lowD k 3) (due k 0%nat)=startMass k. Proof. rewrite cap_row,start_form. reflexivity. Qed.
Lemma due_nn k : (4<=k)%nat -> 0<=due k 0%nat.
Proof. intro K. pose proof (proj1 (due_band k 0 ltac:(lia) ltac:(lia))). unfold lo2K in *. lia. Qed.
Local Opaque Z.of_nat N.of_nat lin3e573_order.valueAt lin3e27_geo.lam2.
Lemma kap_nn k : (4<=k)%nat -> 0<=kap2K k.
Proof. intro K. exact (kap_all k 0 ltac:(lia)). Qed.
Local Transparent Z.of_nat N.of_nat lin3e573_order.valueAt lin3e27_geo.lam2.
Lemma reg_row k : (4<=k)%nat -> RegSz (upperP k).
Proof. intro K. exact (regPL k 1 ltac:(lia)). Qed.
Lemma yq_pos k : (4<=k)%nat -> 0<Yq k 20 5.
Proof. intro K. apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia|lia]. Qed.
Local Opaque startMass limitMass root_power base_power kap2K pK AP N1 N2 M2K lin3h15_e504_hist.due upperP vL capital lowD.
Lemma first_gain : increase 1=273269653501. Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma kap_tiny k : (4<=k)%nat -> 273269653501*kap2K k<=limitMass k.
Proof.
 intro K. pose proof (proj1 (full_limit k 1) (lin3e550_scale.safe_early k 1 ltac:(lia) ltac:(lia))) as X.
 rewrite first_gain in X.
 rewrite start_form in X. pose proof (due_nn k K). pose proof (kap_nn k K). lia.
Qed.
Lemma limit_low k : (4<=k)%nat -> 30*limitMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intro K. pose proof (kap_tiny k K) as A. rewrite limit_form in A |- *.
 pose proof (kap_nn k K) as B.
 pose proof (reg_row k K) as R.
 rewrite cap_form,(lin3h78_wide.ap_form _ R). pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in *.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 revert A B D Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)).
 clear. intros. lia.
Qed.
Theorem under_mass k G : (4<=k)%nat -> 64<=pK k -> 0<=G -> (G+29)*Yq k 20 5*N1<=30*(N2*base_power k) ->
 G*startMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intros K P N H.
 set (I:=(G+29)/30) in *. assert (I0:0<=I) by lia. assert (GI:G<=30*I) by lia.
 assert (YN:0<=Yq k 20 5*N1).
 { apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (yq_pos k K))|vm_compute;discriminate]. }
 assert (T:I*Yq k 20 5*N1<=N2*base_power k).
 { apply (proj2 (Z.mul_le_mono_pos_l _ _ 30 ltac:(lia))). refine (Z.le_trans _ _ _ _ H).
   replace (30*(I*Yq k 20 5*N1)) with (30*I*(Yq k 20 5*N1)) by ring. replace ((G+29)*Yq k 20 5*N1) with ((G+29)*(Yq k 20 5*N1)) by ring.
   apply Z.mul_le_mono_nonneg_r;[exact YN|lia]. }
 pose proof (sharp_limit k I ltac:(lia) P I0 T) as S. pose proof (limit_low k K) as L.
 assert (S0:0<=startMass k).
 { rewrite start_form. pose proof (due_nn k K). pose proof (kap_nn k K). lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ S0 GI) as Q. lia.
Qed.
Theorem under_ap k C m : (4<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (gainAt lam2 C m+29)*Yq k 20 5*N1<=30*(N2*base_power k) -> valueAt (lowD k 3) (due k 0%nat) C m<=AP (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (under_mass k _ K P G0 H) as M. rewrite cap_form in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E. rewrite <-E in M.
 clear - M. lia.
Qed.
Theorem date_between k C : (4<=k)%nat -> rootLimit k C -> ~rootLimit k (S C) -> rootDate k=S C.
Proof.
 intros K A B. pose proof (at_cut k _ C ltac:(lia) (root_date k K)) as L. pose proof (at_cut k _ (S C) ltac:(lia) (root_date k K)) as H.
 pose proof (proj1 L A) as P. assert (J:~(S C<rootDate k)%nat) by (intro W;exact (B (proj2 H W))). lia.
Qed.
Lemma n1_val : N1=3590004782356843500355785734662321680034230697984. Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma n2_val : N2=307673983997509946572800000. Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma band_const x w y : 0<=y -> 1000<=x -> 28*(1021*256*1021*(y*(lam2*x)))<w -> (x+29)*y*N1<=30*(N2*w).
Proof.
 intros Y X A. rewrite n1_val,n2_val. unfold lam2 in *. pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y X) as E.
 replace (y*(68317413376*x)) with (68317413376*(y*x)) in A by ring. replace ((x+29)*y) with (y*x+29*y) by ring.
 revert A E Y. generalize (y*x). clear. intros. lia.
Qed.
End lin3w13_rootg.

Module lin3w22_mid.
Import lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e555_order lin3i04_start lin3e547_product lin3e309_factors lin3w13_rootg.
Local Opaque startMass limitMass base_power pK N1 N2 upperP.
Theorem part_mass k G a b : (4<=k)%nat -> 64<=pK k -> 0<=G -> 0<=a -> 0<b -> (a*G+b)*Yq k 20 5*N1<=b*(N2*base_power k) -> a*G*startMass k<=b*limitMass k.
Proof.
 intros K P N A0 B0 H.
 set (I:=(a*G+b)/b) in *.
 assert (GI:a*G<=b*I) by lia.
 assert (I0:0<=I).
 { apply Z.div_pos;[pose proof (Z.mul_nonneg_nonneg _ _ A0 N);lia|exact B0]. }
 assert (YN:0<=Yq k 20 5*N1).
 { apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (yq_pos k K))|vm_compute;discriminate]. }
 assert (T:I*Yq k 20 5*N1<=N2*base_power k).
 { apply (proj2 (Z.mul_le_mono_pos_l _ _ b B0)). refine (Z.le_trans _ _ _ _ H).
   replace (b*(I*Yq k 20 5*N1)) with (b*I*(Yq k 20 5*N1)) by ring. replace ((a*G+b)*Yq k 20 5*N1) with ((a*G+b)*(Yq k 20 5*N1)) by ring.
   apply Z.mul_le_mono_nonneg_r;[exact YN|lia]. }
 pose proof (sharp_limit k I ltac:(lia) P I0 T) as S.
 assert (S0:0<=startMass k).
 { rewrite start_form. pose proof (due_nn k K). pose proof (kap_nn k K). lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ S0 GI) as Q.
 pose proof (Z.mul_le_mono_nonneg_l _ _ b (Z.lt_le_incl _ _ B0) S) as R. rewrite Z.mul_assoc in R. exact (Z.le_trans _ _ _ Q R).
Qed.
Lemma gain_nn C m : 0<=gainAt lam2 C m.
Proof. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. Qed.
Lemma upper_big k : (4<=k)%nat -> 2^20*(12*Z.of_nat (upperP k)+20)<=4^Z.of_nat (upperP k).
Proof. intro K. apply tiny_pad. pose proof (reg_row k K) as R. unfold RegSz in R. lia. Qed.
End lin3w22_mid.

Module lin3w24_rootg.
Import lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e555_order lin3e573_order
 lin3e669_origin lin3e9_unit lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg.
Local Opaque startMass root_power base_power kap2K pK AP cL20 lin3h15_e504_hist.due upperP vL lowD tollL.
Lemma toll_mass4 k : (4<=k)%nat -> 3*vL lam2 (kap2K k) (tollL (upperP k))<32*lam2*root_power k.
Proof.
 intro K. pose proof (kap_tiny k (ltac:(lia))) as A. rewrite limit_form in A.
 pose proof (kap_nn k (ltac:(lia))) as B. pose proof (reg_row k (ltac:(lia))) as R.
 rewrite cap_form. pose proof (lin3h78_wide.toll_form _ R) as Tf. pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in A. rewrite rp_form.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 unfold lam2.
 revert A B D Big Na Tf. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (tollL (upperP k)).
 clear. intros. lia.
Qed.
Lemma ap_mass k : (4<=k)%nat -> vL lam2 (kap2K k) (AP (upperP k))<8*lam2*root_power k.
Proof.
 intro K. pose proof (kap_tiny k K) as A. rewrite limit_form in A.
 pose proof (kap_nn k K) as B. pose proof (reg_row k K) as R.
 rewrite cap_form,(lin3h78_wide.ap_form _ R). pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in A. rewrite rp_form.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 unfold lam2.
 revert A B D Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)).
 clear. intros. lia.
Qed.
Theorem over_mass k C m X d e : (4<=k)%nat -> 64<=pK k -> (m<=C)%nat -> 0<d -> d*vL lam2 (kap2K k) X<e*lam2*root_power k ->
 lam2*(e*2^32)*base_power k<=d*(gainAt lam2 C m*(cL20*4096*Yq k 20 5)) -> X<valueAt (lowD k 3) (due k 0%nat) C m.
Proof.
 intros K P J E0 U H. destruct (bottom_ready k (ltac:(lia))) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E.
 rewrite cap_form in U.
 destruct (sharp_start k ltac:(lia) P) as [S Er]. rewrite Er in U.
 assert (B:0<base_power k) by (rewrite bp_form;apply Z.pow_pos_nonneg;lia).
 assert (M:e*lam2*(2^32*base_power k^16)<=d*(gainAt lam2 C m*startMass k)).
 { clear E U Er. set (I:=gainAt lam2 C m) in *. clearbody I. set (m0:=startMass k) in *. clearbody m0.
   set (y:=cL20*4096*Yq k 20 5) in *. clearbody y. set (x:=base_power k) in *. clearbody x.
   assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
   apply (proj2 (Z.mul_le_mono_pos_r _ _ x B)).
   pose proof (Z.mul_le_mono_nonneg_r _ _ (x^15*x) (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ P15 B)) H) as H1.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G0 S) as S1.
   replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
   replace (e*lam2*(2^32*x^16)*x) with (lam2*(e*2^32)*x*(x^15*x)) by ring.
   replace (d*(I*m0)*x) with (d*(I*(m0*x))) by ring.
   pose proof (Z.mul_le_mono_nonneg_l _ _ d (Z.lt_le_incl _ _ E0) S1). lia. }
 rewrite <-E in M. assert (V:d*(68317413375*X+kap2K k)<d*(68317413375*valueAt (lowD k 3) (due k 0%nat) C m+kap2K k)) by lia.
 apply Z.mul_lt_mono_pos_l in V;[lia|exact E0].
Qed.
Theorem over_toll4 k C m : (4<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 lam2*2^37*base_power k<=3*(gainAt lam2 C m*(cL20*4096*Yq k 20 5)) ->
 tollL (upperP k)<=valueAt (lowD k 3) (due k 0%nat) C m.
Proof. intros K P J H. apply Z.lt_le_incl. exact (over_mass k C m _ 3 32 K P J eq_refl (toll_mass4 k K) H). Qed.
End lin3w24_rootg.

Module lin3w27_under.
Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit
 lin3i04_start lin3e309_factors lin3w13_rootg.
Local Opaque base_power kap2K pK AP N1 N2 lin3h15_e504_hist.due upperP lowD.
Theorem under_ap_sharp k C m : (4<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (1000*gainAt lam2 C m+31999)*Yq k 20 5*N1<=31999*(N2*base_power k) ->
 valueAt (lowD k 3) (due k 0%nat) C m<=AP (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 pose proof (lin3w22_mid.part_mass k _ 1000 31999 K P (lin3w22_mid.gain_nn C m) ltac:(lia) ltac:(lia) H) as M. rewrite <-Z.mul_assoc in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite lin3w13_rootg.cap_row,lin3w13_rootg.mass_row,lin3w13_rootg.lam_row in E. rewrite <-E in M. clear E H.
 pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w13_rootg.limit_form in A,M. pose proof (lin3w13_rootg.kap_nn k K) as B.
 rewrite (lin3h78_wide.ap_form _ (lin3w13_rootg.reg_row k K)).
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite lin3w13_rootg.m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 revert A B M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) C m). clear. intros. lia.
Qed.
End lin3w27_under.

Module lin3exv_rows.
(* The next row's marker 0 is about four times the value, for every level k and row j.  Coordinates: j = row - 2 (lin3w11_rows.isRow), the root row is lowD k 3.
   four_exact / root_four_exact: the exact identity on masses.  At t: the row at date 4t, marker 2t (its price at a date 0 mod 4); the root at date 4t-1, marker 2t (its extra marker (C+1)/2 at C = 3 mod 4);
   the next row at date t-3, marker 0. *)
Import lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product
 lin3e549_second lin3e555_order lin3e573_order lin3w11_mass lin3w11_rows lin3exv_law.
Local Opaque lamT.
Lemma lam_S i : lamT (S i)=mm (lamT i)*mm (lamT i). Proof. exact (next_square (lamT i)). Qed.
Lemma size_S k i : 4^Z.of_nat (PL k (S i))=65536*(4^Z.of_nat (PL k i))^4. Proof. exact (lin3h78_sharp.pow_next (PL k i)). Qed.
Lemma kap_unit k i : (3<=k)%nat ->
 kapT k (S i)=Sp (lamT i)*((lamT i-1)*(64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17)+10*kapT k i).
Proof.
 intro K. pose proof (lin3e237_budget.row_const _ (lin3e42_fast.regA_PL k (S i) K)) as C.
 change (kapT k (S i)) with (kapLv (lamT i) (kapT k i) (PL k (S i))).
 pose proof (kapLv_form (lamT i) (kapT k i) (PL k (S i)) 0) as B. rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B. unfold Sp,mm.
 replace (0-4-lin3e39_sz.CONL (PL k (S i))) with (64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17) by lia. reflexivity.
Qed.
Lemma cr_small k : (5<=k)%nat -> 0<=lin3e35_hcr.crK k<=4^Z.of_nat (lin3e35_kap.PK k)/16.
Proof.
 intro K. pose proof (lin3w07_sharp.base_big k ltac:(lia)) as W. rewrite lin3e309_factors.base_four. unfold lin3e309_factors.base_power in *. unfold lin3e35_hcr.crK.
 replace (16*(2^pK k)^4) with ((2^pK k)^4*16) by ring. rewrite Z.div_mul by lia.
 assert (E:2^Z.of_nat (lin3e35_kap.PbK k)=2*2^pK k).
 { unfold lin3e35_kap.PbK,pK. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 assert (F:4^Z.of_nat k<=2^pK k).
 { change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;[lia|]. unfold pK,lin3e35_kap.P0K.
   pose proof (lin3e35_hcr.lK_Z k ltac:(lia)) as L. assert (Z.of_nat k<4^Z.of_nat k) by (apply Z.pow_gt_lin_r;lia). rewrite N_nat_Z. lia. }
 rewrite E. assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia). change (2^9) with 512 in W. set (w:=2^pK k) in *. clearbody w.
 replace (w^4) with (w*(w*(w*w))) by ring. assert (262144<=w*w) by nia. assert (w*262144<=w*(w*w)) by (apply Z.mul_le_mono_nonneg_l;lia). nia.
Qed.
Theorem kap_small k i : (5<=k)%nat -> 0<=kapT k i<=(lamT i-1)*(65*4^Z.of_nat (PL k i)).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (cr_small k K) as C. change (PL k 0) with (lin3e35_kap.PK k). change (kapT k 0) with (kap2K k). rewrite kap2K_G.
   pose proof (lin3e237_budget.row_const _ (lin3e42_fast.regA_PL k 0 ltac:(lia))) as Co. change (PL k 0) with (lin3e35_kap.PK k) in Co.
   pose proof (kapLv_form 256 (lin3e35_hcr.crK k) (lin3e35_kap.PK k) 0) as B. rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
   pose proof (lin3e305_room.wide_size _ (proj1 (lin3e42_fast.regA_PL k 0 ltac:(lia)))) as Wd. change (PL k 0) with (lin3e35_kap.PK k) in Wd.
   change (lamT 0) with 68317413376. change ((4*256+1)*(256*muL 256+1)) with 267911425.
   pose proof (Z.mul_div_le (4^Z.of_nat (lin3e35_kap.PK k)) 16 ltac:(lia)). set (A:=4^Z.of_nat (lin3e35_kap.PK k)) in *. set (q:=A/16) in *. clearbody A q. lia.
 - rewrite (kap_unit k i ltac:(lia)),lam_S. set (l:=lamT i) in *. pose proof (lam_big i) as L. fold l in L. pose proof (sp_unit l) as U. pose proof (sp0 l L) as S0.
   pose proof (lin3e305_room.wide_size _ (proj1 (lin3e42_fast.regA_PL k (S i) ltac:(lia)))) as Wd.
   assert (Pp:1<=4^Z.of_nat (PL k i)) by (apply (Z.pow_le_mono_r 4 0);lia).
   assert (Pn:650*4^Z.of_nat (PL k i)<=4^Z.of_nat (PL k (S i))).
   { rewrite size_S. set (y:=4^Z.of_nat (PL k i)) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia. }
   set (X:=4^Z.of_nat (PL k (S i))) in *. set (Y:=4^Z.of_nat (PL k i)) in *. set (P:=Z.of_nat (PL k (S i))) in *. assert (P0:0<=P) by (unfold P;lia). clearbody X Y P l.
   change (2^20) with 1048576 in L.
   assert (Up:(l-1)*(64*X-18*P-17)+10*kapT k i<=(l-1)*(65*X)).
   { apply Z.le_trans with ((l-1)*(64*X)+10*((l-1)*(65*Y)));[|replace ((l-1)*(64*X)+10*((l-1)*(65*Y))) with ((l-1)*(64*X+650*Y)) by ring;apply Z.mul_le_mono_nonneg_l;lia].
     assert ((l-1)*(64*X-18*P-17)<=(l-1)*(64*X)) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
   split.
   + apply Z.mul_nonneg_nonneg;[lia|]. assert (0<=(l-1)*(64*X-18*P-17)) by (apply Z.mul_nonneg_nonneg;lia). lia.
   + rewrite <-U. replace (Sp l*(l-1)*(65*X)) with (Sp l*((l-1)*(65*X))) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem mm_small k i : (5<=k)%nat -> mm (lamT i)<=4^Z.of_nat (PL k i).
Proof.
 intro K. induction i as [|i IH].
 - apply Z.le_trans with (4^976);[vm_compute;discriminate|]. apply Z.pow_le_mono_r;[lia|]. pose proof (proj1 (regPL k 0 ltac:(lia))). lia.
 - rewrite size_S,lam_S. set (y:=4^Z.of_nat (PL k i)) in *. pose proof (lam_big i) as L. pose proof (proj1 (mm_big _ L)) as M. change (2^41) with 2199023255552 in M.
   set (m:=mm (lamT i)) in *. clearbody m y. assert (A:mm (m*m)<=4*((m*m)*(m*m))) by (unfold mm,muL;assert (0<=m*m) by nia;lia).
   assert (C:(m*m)*(m*m)<=(y*y)*(y*y)) by (apply Z.mul_le_mono_nonneg;nia).
   replace (y^4) with ((y*y)*(y*y)) by ring. assert (0<=(y*y)*(y*y)) by nia. lia.
Qed.
Lemma gain_even l t : (0<l) -> gainAt l (4*t) (2*t)=mm l^Z.of_nat (2*t).
Proof. intro L. unfold gainAt,mm. replace (4*t-2*t)%nat with (2*t)%nat by lia. rewrite Z.pow_mul_l. ring. Qed.
Lemma gain_root l t : (1<=t)%nat -> l*gainAt l (4*t-1) (2*t)=mm l^Z.of_nat (2*t).
Proof.
 intro T. unfold gainAt,mm. replace (4*t-1-2*t)%nat with (2*t-1)%nat by lia. rewrite Z.pow_mul_l.
 replace (Z.of_nat (2*t)) with (Z.succ (Z.of_nat (2*t-1))) by lia. rewrite (Z.pow_succ_r l) by lia. ring.
Qed.
Lemma gain_base l h : gainAt l h 0=l^Z.of_nat h.
Proof. unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma power_split m t : (3<=t)%nat -> m^3*((m*m)^Z.of_nat (t-3)*m^3)=m^Z.of_nat (2*t).
Proof.
 intro T. replace (m*m) with (m^2) by ring. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma row_mass_at k j d r u i : isRow k j d r -> (i<=u)%nat ->
 (lamT (S j)-1)*valueAt d r u i+kapT k (S j)=gainAt (lamT (S j)) u i*massR k j.
Proof. intros (D & El & Ek & Ep & Em) I. pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. exact V. Qed.
Lemma root_mass_at k u i : (6<=k)%nat -> (i<=u)%nat ->
 (lamT 0-1)*valueAt (lowD k 3) (due k 0) u i+kapT k 0=gainAt (lamT 0) u i*startMass k.
Proof.
 intros K I. pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k (lin3r_rules.le_4_6 _ K)))) as D.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) u i D I) as V. rewrite lin3w13_rootg.cap_row,lin3w13_rootg.mass_row,lin3w13_rootg.lam_row in V. exact V.
Qed.
(* The exact identity, row j to row j+1 *)
Theorem four_exact k j d r d' r' t : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (3<=t)%nat ->
 let l:=lamT (S j) in let X:=4^Z.of_nat (dP d) in
 mm l^3*((lamT (S (S j))-1)*valueAt d' r' (t-3) 0+kapT k (S (S j)))=Sp l*Gr l X*((l-1)*valueAt d r (4*t) (2*t)+kapT k (S j)).
Proof.
 intros K R R' T l X. unfold l,X. clear l X. rewrite (row_mass_at k j d r (4*t)%nat (2*t)%nat R ltac:(lia)),(row_mass_at k (S j) d' r' (t-3)%nat 0%nat R' ltac:(lia)).
 destruct R as (_ & _ & _ & Ep & _). rewrite Ep. pose proof (lamT_ge (S j)) as L. rewrite gain_base,gain_even by lia. cbn [massR]. rewrite child_form,(lam_S (S j)).
 rewrite <-(power_split (mm (lamT (S j))) t T). ring.
Qed.
Lemma root_alg l N M B G0 x3 S G : l<>0 -> l*B=x3*(S*G*M) -> l*G0=x3*(N*x3) -> x3*(N*B)=S*G*(G0*M).
Proof.
 intros L EB EG. apply (Z.mul_reg_l _ _ l L). replace (l*(x3*(N*B))) with (x3*N*(l*B)) by ring. rewrite EB.
 replace (l*(S*G*(G0*M))) with (S*G*M*(l*G0)) by ring. rewrite EG. ring.
Qed.
Lemma base_child k : lamT 0*basePrice k=mm (lamT 0)^3*(Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (upperP k))*startMass k).
Proof.
 unfold basePrice. rewrite factor_form. change lam2 with (lamT 0). generalize (Sp (lamT 0)) (Gr (lamT 0) (4^Z.of_nat (upperP k))) (startMass k).
 unfold mm. generalize (muL (lamT 0)). generalize (lamT 0). clear. intros l u s g m. ring.
Qed.
Theorem root_four_exact k d' r' t : (6<=k)%nat -> isRow k 0 d' r' -> (3<=t)%nat ->
 let l:=lamT 0 in let X:=4^Z.of_nat (upperP k) in
 mm l^3*((lamT 1-1)*valueAt d' r' (t-3) 0+kapT k 1)=Sp l*Gr l X*((l-1)*valueAt (lowD k 3) (due k 0) (4*t-1) (2*t)+kapT k 0).
Proof.
 intros K R' T l X. unfold l,X. clear l X. rewrite (root_mass_at k (4*t-1)%nat (2*t)%nat K) by lia. rewrite (row_mass_at k 0 d' r' (t-3)%nat 0%nat R' ltac:(lia)).
 rewrite gain_base,(lam_S 0). pose proof (base_child k) as B. pose proof (gain_root (lamT 0) t ltac:(lia)) as G. rewrite <-(power_split (mm (lamT 0)) t T) in G.
 change (massR k 0) with (basePrice k). refine (root_alg (lamT 0) _ _ _ _ _ _ _ _ B G). pose proof (lamT_ge 0) as L. intro Z0. rewrite Z0 in L. apply L. reflexivity.
Qed.
End lin3exv_rows.

Module lin3x92_cap.
Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find lin3e659_bound.
Local Opaque AP.
Lemma marker_gone d r u : AP (dP d)<valueAt d r u 0 -> wideMarker d r u=0%nat.
Proof.
 intro H. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (_ & _ & G). fold (wideMarker d r u) in G.
 destruct (Nat.eq_dec (wideMarker d r u) 0);[assumption|].
 specialize (G 0%nat ltac:(lia)). apply Z.leb_le in G. lia.
Qed.
End lin3x92_cap.

Module lin3w23_marker.
Import lin3e659_bound lin3e699_pin lin3e27_geo lin3e83_law lin3e257_measured lin3e504_hist lin3e555_order lin3e699_guard lin3e699_bound lin3e696_room
 lin3e671_law.
Local Transparent pK.
Theorem last_marker k : (6<=k)%nat -> 64<=pK k -> (0<wideMarker (lowD k 3) (due k 0%nat) (lastTurn k))%nat.
Proof.
 intros K P. destruct (turn_spec k K) as (T & _ & All). pose proof (room_past k _ K (root_date k (lin3r_rules.le_4_6 _ K))) as Rm.
 destruct (lastTurn k) as [|p] eqn:E;[exfalso;lia|].
 pose proof (All p (Nat.lt_succ_diag_r p)) as A. unfold turnsOK in A. apply Z.ltb_lt in A. rewrite lin3w02_s16gen.charge_measured in A.
 apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|].
 rewrite lin3w13_rootg.dp_row. apply lin3w13_rootg.under_ap;[exact (lin3r_rules.le_4_6 _ K)|exact P|lia|].
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 unfold measured in A. replace (Z.of_nat (p+2)) with (Z.succ (Z.of_nat (S p))) in A by lia.
 rewrite Z.pow_succ_r in A by lia.
 pose proof (lin3w13_rootg.yq_pos k (lin3r_rules.le_4_6 _ K)) as Y.
 assert (X:1000<=lam2^Z.of_nat (S p)).
 { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (0<lam2^Z.of_nat p) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   change lam2 with 68317413376 at 1. lia. }
 rewrite lin3w13_rootg.bp_form. apply lin3w13_rootg.band_const;[lia|exact X|].
 assert (N:0<=Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia]]).
 revert A N. generalize (Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) (2^pK k). clear. intros. lia.
Qed.
End lin3w23_marker.

Module lin3xu2_enter.
(* how a climber with price x > AP P comes to `highSlot`: it drops the marker of the last saved gap, the fresh register of size P stands
   in front of the slot marker with x cells left, drops the six-gap marker 6 LpN P + 2, and crosses the slot marker with size P - 1. The landing premise is LandG at size K = P - 1. Any residue class cl, no route.
   Also: `windowed` from a residue (root scale and row-three scale). *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_ret lin3d25_train lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e17_law
 lin3e17_val lin3e24_end lin3e24_law lin3e108_end lin3e28_merge lin3e35_kap lin3e35_cst lin3e35_size lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e772_index
 lin3e774_residue lin3e774_clock lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3xu2_seed lin3xu2_core.
Local Opaque KR.
Lemma windowed_residue P h x c : digits P h (lowStart P x) -> x mod mZ h=c ->
 mwin false P h h (Z.to_N (chargeAt P c mod scale (S (S h))))=true -> windowed P h x.
Proof.
 intros D R W. split;[exact D|].
 assert (M4:scale (S (S h))=4*mZ h) by (rewrite scaleS;reflexivity).
 pose proof (mZ_pos h) as Pm. pose proof (Z.div_mod x (mZ h) ltac:(lia)) as E. rewrite R in E.
 replace (chargeAt P x) with (chargeAt P c+x/mZ h*scale (S (S h))) by (unfold chargeAt;rewrite M4;lia).
 rewrite Z.mod_add by (rewrite M4;lia). exact W.
Qed.
Lemma windowed_root k x : (3<=k)%nat -> x mod mZ (k+5)=c2K k -> windowed (lin3e38_lvl.PL k 1) (k+5) x.
Proof.
 intros K R. apply (windowed_residue _ _ _ (c2K k));[|exact R|exact (lin3e38_win.mwin2_K k K)].
 exact (proj1 (lin3exk_contact.root_shift k x 24 K R)).
Qed.

(* the climber in front of the last saved marker: price x = what is left of the gap *)
Theorem enter_high cl P s n G x :
 RegSz P -> uOK cl=true -> URun cl -> (ue cl<=4096)%N -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=x -> 0<=x ->
 0<=UKg (P-1)-UKg P+x -> LandG cl (P-1) (Z.to_N (UKg (P-1)-UKg P+x)) -> 
 exists a b,highSlot P x a b (sixGap P-ue cl) /\
 forall l rr,cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (map N.to_nat (dtsN P)) rr) -[tm]->*
  pos (P-1) a b (sixGap P-ue cl) P (ls l (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N])) rr.
Proof.
 intros Rg Ok Run Small Hs Ex X0 R0 Land.
 pose proof (proj1 Rg) as Big. pose proof (lin3e767_cross.ample P Rg) as Am.
 set (K:=(P-1)%nat) in *. assert (EP:P=S K) by (unfold K;lia).
 pose proof (UKg_C P) as UC. rewrite (UoN_R P Rg),(KdC_R P Rg) in UC.
 pose proof (UKg_gen K ltac:(lia)) as UK0. change (lin3e9_inv.kap K) with (kapG 3 K) in UK0.
 pose proof (KR_UKg K ltac:(lia)) as KK. pose proof (KR_KU K ltac:((clear - Big K; lia))) as KU0. pose proof (KR_R P Rg) as KP.
 pose proof (LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. pose proof (LpN_S K) as LS. rewrite <-EP in LS.
 pose proof (kapG_le 3 K) as K3. pose proof (LpN_lin P) as Lin.
 assert (Six:Z.of_N (sixGap P)=6*Z.of_N (LpN P)) by (unfold sixGap;rewrite lin3e0_fastphi.LpF_eq;lia).
 set (G1:=(G-bOf (S P) s)%N). assert (EG:Z.of_N G1=x) by (unfold G1;(clear - Am Big Ex K LP LS Lin R0 Six UC UK0; lia)).
 destruct (fresh_gap K G1 (UKg P-x) ltac:(lia) ltac:(rewrite <-EP;lia) ltac:(lia)) as [Hb Er]. rewrite <-EP in Hb,Er.
 replace (UKg K-UKg P+x) with (Z.of_N (G1-bOf P (freshN P))) in Land by lia. rewrite N2Z.id in Land.
 destruct Land as (u & hb & HL).
 assert (Unit:let s':=exSG cl K u hb in let n':=exNG cl K u hb in forall l rr,(s'<=2*LpN (S K))%N /\ (65<=n')%N /\
   3*Z.of_N s'+Z.of_N n'+3*(UKg K-(UKg P-x))=KU K /\ Z.of_N (bOf (S K) s')+Z.of_N (ue cl)-4=KR K-4*(UKg K-(UKg P-x)) /\
   cfgR l 2 (enc (phiO P (N.to_nat (freshN P)))) (tc t1 *> [S0]^^(N.to_nat G1) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> rr) -[tm]->*
   cfgR (ls l [2;N.to_nat (N.of_nat (6*Lp P+2))]%nat) (N.to_nat n') (enc (phiO P (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat (sixGap P-ue cl)) *> rr)).
 { intros s' n' l rr. pose proof (eG_unit_w cl Ok Run K ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia)) (freshN P) 2 G1 (sixGap P) l rr u hb) as Go.
   rewrite <-EP in Go. specialize (Go (fresh_le P) Hb HL Am). cbv zeta in Go. rewrite Er in Go. rewrite <-EP.
   destruct Go as (A1 & A2 & A3 & A4 & Go). split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
   replace (N.to_nat (N.of_nat (6*Lp P+2))) with (6+3*N.to_nat (freshN P)+N.to_nat 2)%nat by (pose proof (fresh_block P);lia). exact Go. }
 cbv zeta in Unit.
 destruct (Unit 0inf 0inf) as (A1 & A2 & A3 & A4 & _).
 set (a:=exSG cl K u hb) in *. set (b:=exNG cl K u hb) in *.
 assert (EA:lowAim K a (sixGap P-ue cl)=lowStart P x+2*scale (S P)).
 { unfold lowAim,lowStart,chargeAt. rewrite (low_correction K ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia))),(scaleS P). (clear - A4 Big EG Er G1 K KK LP LS Lin Six Small UC UK0 a; lia). }
 assert (EB:label a b=KR P-3*x+6) by (unfold label;(clear - A3 Am Big EG Er G1 Hb K K3 KK KP KU0 LP LS Lin Six UC UK0 a b; lia)).
 exists a,b. split.
 - unfold highSlot. fold K. split;[(clear - A4 Am Big EG Er G1 Hb K K3 KK LS Lin Six Small UC UK0 a; lia)|]. split;[rewrite EP;exact A1|]. split;[unfold lowStart,chargeAt;rewrite (scaleS P);(clear - Big EG Er G1 K LP LS Lin UC UK0; lia)|exact (conj EA EB)].
 - intros l rr.
   pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia))) as Ef.
   destruct (lin3s3_fdesc.flevel_spec (S P) t1 s G _ l (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (map N.to_nat (dtsN P)) rr)
      (or_intror eq_refl) ltac:((clear - Big; lia)) Hs Ef) as (_ & R1).
   eapply evstep_trans;[exact R1|]. replace (S P-1)%nat with P by (clear - Am Big EG Er G1 Hb K K3 LP LS Lin Six UC UK0; lia). fold G1.
   destruct (Unit (ls l [2;6+3*N.to_nat s+N.to_nat n]%nat) (trainR (map N.to_nat (dtsN P)) rr)) as (_ & _ & _ & _ & Go).
   unfold pos. rewrite <-EP. change (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N]) with ([2;N.to_nat (N.of_nat (6*Lp P+2))]++btoks [(6+3*s+n)%N])%nat.
   rewrite ls_app3. cbn [btoks flat_map app]. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
   replace (N.to_nat (freshN P)) with (2*Lp P-2)%nat in Go by (pose proof (fresh_block P);(clear - Am Big EG Er G1 H Hb K K3 LS Lin Six UC UK0; lia)).
   exact Go.
Qed.
End lin3xu2_enter.

Module lin3xu2_row.
(* The cascade as a visit of a row.  Any frame d, any row (rs any list, so any row index), no route, no level; the residue only through `windowed`.
   cascade_row  strip j, contact inside the slot marker (lin3xd0_row.shortScan);  high_row  strip S i, price past the slot marker (last landing at size P - 1, as in the lean law);
   lean_row     15A > 512 X: the register falls as a whole train of size q (the lean law's tape at i = 0). *)
(* the markers a visit leaves, first dropped first, then its token *)
Import lin3e15_ucls lin3e15_cross lin3e41_tow lin3e276_trail lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd
 lin3s3_ret lin3m2_ahalf lin3e8_arith lin3e9_ret lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_val lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr lin3e525_tick
 lin3e525_pass lin3e40_cross lin3e38_sz lin3e223_place lin3e280_gap lin3e672_lean lin3e774_residue lin3e103_asc lin3e108_end lin3e772_index lin3e775_base
 lin3e775_walk lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu2_enter.
Definition dropped (ms:list Z) (tok:Z) := map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)].
Definition shortTape g R q n T := sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R.
Definition cascadeBack P j x g R := let '(ws,(q,n,T,v)):=cascade P j x in trailRuns (dropped (ws++[v]) (shortToken q n T)) (shortTape g R q n T).
Definition highBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (shortToken q n T)) (shortTape g R q n T).
Definition leanBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2))) (placeTape q n T g R).

Lemma gaps_many ms : forall m t,
 gapsR (rev (map Z.to_N (m::ms))) t=[S0]^^(N.to_nat (Z.to_N m-2)) *> trailR (map (fun m=>Z.to_N (m-2)) ms) ([S1]^^6 *> t).
Proof.
 intros m t. cbn [map]. rewrite gapsR_trail,map_map. do 2 f_equal. apply map_ext. intro z. lia.
Qed.
Lemma lift P r rs X Y s n g R Bs ms tok W :
 (1<=P)%nat -> X=Z.of_N (6+3*s+n) -> left_labels P rs r s n Bs -> ge2 Bs -> ms<>[] -> Forall (fun m=>6<=m) ms -> 2<=tok ->
 (forall l,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf))) -[tm]->+
   Walk l (rev (map Z.to_N ms)++Bs) (Z.to_N tok) W) ->
 AscWR P s n Y [(gapsOf P rs++[sixGap P],Some g,None)] R (Z.to_N X) [(gapsOf P (removelast (newL P r rs)),None,None)] (trailRuns (dropped ms tok) W).
Proof.
 intros HP EX Lab HB Ne All Tok Run l.
 exists (rev (map Z.to_N ms)++Bs),(Z.to_N tok),W. split.
 - unfold Arr. rewrite denZ_cons,denA_some by exact HP. exact (Run l).
 - split;[apply Forall_app;split;[apply Forall_rev,Forall_map;revert All;apply Forall_impl;intros z Hz;lia|exact HB]|]. split;[lia|].
   destruct ms as [|m ms];[contradiction|].
   rewrite gapsR_app,gaps_many.
   assert (EX0:Z.to_N X=bigToken s n) by (unfold bigToken;lia). rewrite EX0.
   pose proof (restore_row P r rs s n Bs (Z.to_N m) (trailRuns (map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)]) W) Lab) as RR.
   rewrite trailRuns_den,trailR_app,trailR_one in RR. replace (Z.to_N (tok-2)) with (Z.to_N tok-2)%N in RR by lia.
   refine (eq_trans RR _). unfold restored,dropped. cbn [map app].
   rewrite !denZ_cons. cbn [runsZ runsA runsB]. rewrite !trailRuns_den,!trailR_app,?trailR_one.
   replace (Z.to_N m-2)%N with (Z.to_N (m-2)) by lia.
   replace (Z.to_N tok-2)%N with (Z.to_N (tok-2)) by lia. cbn [trailR].
   rewrite ?trailR_app. cbn [trailR]. reflexivity.
Qed.
Definition labelsFit ws v := Forall (fun m=>6<=m) ws /\ 6<=v.
Lemma fit_all ws v : labelsFit ws v -> Forall (fun m=>6<=m) (ws++[v]).
Proof. intros [A B]. apply Forall_app. split;[exact A|constructor;[exact B|constructor]]. Qed.
Lemma marks_rev ws v (Bs:list N) : rev (map Z.to_N (ws++[v]))++Bs=Z.to_N v::leftOf ws++Bs.
Proof. rewrite map_app,rev_app_distr. reflexivity. Qed.
(* the shorter child's end, behind any markers *)
Lemma child_walk P start ws q n T v g R Bs :
 (q+n<=2*P)%nat -> 6<=v -> lin3e776_enough.enoughSlot P g -> childOf start ws q n T v ->
 5<=shortToken q n T /\ forall l,start (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
  Walk l (rev (map Z.to_N (ws++[v]))++Bs) (Z.to_N (shortToken q n T)) (shortTape g R q n T).
Proof.
 intros J V6 Fee (i & m & Bill & Run). pose proof (short_cost P q n T i m J Bill) as Small.
 unfold lin3e776_enough.enoughSlot in Fee. pose proof (scale_pos P) as X0.
 assert (Hg:(4100<=g)%N) by (clear - Fee X0;nia).
 assert (Room:shortCost q n T<=Z.of_N g-4) by (clear - Small Fee;lia).
 split;[exact (proj1 (short_walk q n T v i m g Bs 0inf R Bill Hg V6 Room))|]. intro l.
 rewrite marks_rev. pose proof (Run g (ls l (btoks Bs)) (den R 0inf) Hg) as Go.
 rewrite <-ls_app3,<-btoks_app in Go.
 exact (progress_trans _ _ _ _ Go (proj2 (short_walk q n T v i m g (leftOf ws++Bs) l R Bill Hg V6 Room))).
Qed.

Theorem cascade_row d r rs g R j :
 let P:=dP d in let x:=lastPaid P r rs in
 lin3xd0_row.shortScan d r rs -> (2<=dh d)%nat -> (dh d+j<P)%nat -> windowed P (dh d) x -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (cascadeBack P j x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (lin3xd0_row.cross_short d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & Cr & E0 & CD & Labels).
 fold P in Cr,CD,Labels. fold x in CD. destruct Cr as (Ge & _ & Cross).
 pose proof (lin3xu9_cast.visitBG lin3e774_land.good lin3xu9_res.res_good P (dh d) x a b (ue (dcl d)) j Reg H2 Lg (lin3xu9_cast.fam_windowed _ _ _ W) (conj E0 CD) On) as V. unfold cascadeBack.
 destruct (cascade P j x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Kid].
 destruct (child_walk P _ ws q u T v g R Bs ltac:(lia) V6 Fee Kid) as [Tok Run].
 apply (lift P r rs X Y s n g R Bs (ws++[v]) (shortToken q u T) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - destruct ws;discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. unfold lin3e230_enter.upAt. exact (evstep_progress_trans _ _ _ _ (Cross l _) (Run l)).
Qed.

(* a paid contact v at size P: it lands and the marker behind it is long.  Asked of every contact but the last: the last, x, is past the last landing of size P
   (x > AP P), so asking it there would make the premise empty; it lands at size P - 1 instead. *)
Definition paidAt d v := let P:=dP d in dlo d<=v<=AP P /\ LandG (dcl d) P (Z.to_N v).
Definition highScan d r rs := let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 Forall (fun v=>dlo d<=v<=AP P) rs /\ Forall (paidAt d) (removelast (newL P r rs)) /\
 0<=x /\ 0<=UKg (P-1)-UKg P+x /\ LandG (dcl d) (P-1) (Z.to_N (UKg (P-1)-UKg P+x)).
Lemma cross_front d r rs : let P:=dP d in
 LvD d -> (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) -> Forall (fun v=>dlo d<=v<=AP P) rs -> Forall (paidAt d) (removelast (newL P r rs)) ->
 CrossG (dcl d) P r (gapsOf P rs) /\ trR (KR P) r (map gz (gapsOf P rs))=newL P r rs.
Proof.
 intros P D Gap Rs Paid. pose proof D as (_ & _ & _ & LO & _).
 assert (V:Forall (fun x=>4100<=KR P+4-3*x) rs) by (eapply Forall_impl;[exact Gap|exact Rs]).
 destruct (gap_data P rs V) as [E Big]. rewrite E.
 split;[split;[exact Big|]|reflexivity]. rewrite E.
 eapply Forall_impl;[|exact Paid]. intros x [Bd Ld]. split;[lia|exact Ld].
Qed.
Lemma enter_row d r rs s n Y :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b G,ge2 Bs /\ left_labels P rs r s n Bs /\ highSlot P x a b G /\
 forall l t,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) t)) -[tm]->*
  pos (P-1) a b G P (ls l (btoks (N.of_nat (6*Lp P+2)::Bs))) t.
Proof.
 intros P x (D & Reg & Gap & Rs & Paid & X0 & R0 & Land) S0 Er. fold P in Reg,Gap,Rs,Paid. fold P in X0,R0,Land. fold x in X0,R0,Land.
 pose proof D as (HP & _ & (Ok & Run & Bound) & LO & _).
 fold P in HP.
 destruct (cross_front d r rs D Gap Rs Paid) as [V Q]. fold P in V,Q.
 assert (Xl:rAt (KR P) r (map gz (gapsOf P rs))=x) by (rewrite <-trR_last,Q;reflexivity).
 rewrite <-Er in V.
 destruct (crossU_run (dcl d) P Ok Run ltac:(lia) ltac:(lia) (gapsOf P rs) s n Y S0 V) as (Bs & s1 & n1 & (Ge & Hs1 & Cross) & Last & Lab).
 rewrite Er in Last,Lab. rewrite Xl in Last. rewrite Q in Lab.
 destruct (enter_high (dcl d) P s1 n1 (geOf (dcl d) Y (gapsOf P rs)) x Reg Ok Run ltac:(lia) Hs1 Last X0 R0 Land) as (a & b & Slot & Go).
 exists ((6+3*s1+n1)%N::Bs),a,b,(sixGap P-ue (dcl d))%N. split;[constructor;[lia|exact Ge]|]. split.
 - unfold left_labels. cbn [rev]. rewrite map_app. cbn [map]. rewrite Lab. f_equal. rewrite (KR_KU P ltac:(lia)). reflexivity.
 - split;[exact Slot|]. intros l t. rewrite trailR_app,trailR_one. unfold lin3e230_enter.upAt.
   eapply evstep_trans;[apply Cross|].
   change (N.of_nat (6*Lp P+2)::(6+3*s1+n1)%N::Bs) with ([N.of_nat (6*Lp P+2);(6+3*s1+n1)%N]++Bs). rewrite btoks_app,ls_app3. apply Go.
Qed.
Lemma six_label P : N.of_nat (6*Lp P+2)=Z.to_N (sixLabel P).
Proof. unfold sixLabel. rewrite LpN_eq. lia. Qed.
Lemma high_side P ws v (Bs:list N) : rev (map Z.to_N ((sixLabel P::ws)++[v]))++Bs=rev (map Z.to_N (ws++[v]))++N.of_nat (6*Lp P+2)::Bs.
Proof. rewrite six_label. cbn [app map rev]. rewrite <-app_assoc. reflexivity. Qed.
Theorem high_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (highBack P i x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (lin3xu9_cast.visitHG lin3e774_land.good lin3xu9_res.res_good P (dh d) x a b G i H2 Lg (lin3xu9_cast.fam_windowed _ _ _ W) Slot On) as V. unfold highBack.
 destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Kid].
 destruct (child_walk P _ ws q u T v g R (N.of_nat (6*Lp P+2)::Bs) ltac:(lia) V6 Fee Kid) as [Tok Run].
 apply (lift P r rs X Y s n g R Bs ((sixLabel P::ws)++[v]) (shortToken q u T) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. rewrite high_side. exact (evstep_progress_trans _ _ _ _ (Cross l _) (Run l)).
Qed.
Theorem lean_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (leanBack P i x g R).
Proof.
 intros P x Scan H2 Lg W Hi Fell X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (lin3xu9_cast.placeH P (dh d) x a b G i H2 Lg W Slot Hi) as V. unfold leanBack.
 destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Go].
 apply (lift P r rs X Y s n g R Bs ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2)) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. rewrite high_side,marks_rev. replace (Z.to_N (Z.of_nat (6*Lp q+2))) with (N.of_nat (6*Lp q+2)) by lia.
   refine (evstep_progress_trans _ _ _ _ (Cross l _) (Go Fell l _ g R _)). constructor;[lia|exact Ge].
Qed.
End lin3xu2_row.

Module lin3xu2_inst.
(* The frames in use meet the premises of the cascade: the frames of the root and of row two (scale P2, modulus h = k + 5) and that of row three (scale
   P4, h = k + 9). The landing premise of the high entry follows from the frame's residue (`high_land`). *)
(* the last landing, from the frame's residue *)
Import lin3e15_ucls lin3e15_cross lin3e41_tow lin3e316_wide lin3e9_inv lin3e11_inv lin3e34_tr lin3e108_end lin3e227_upper lin3e525_tick lin3e40_cross
 lin3e38_sz lin3e672_lean lin3e672_budget lin3e774_residue lin3e772_index lin3e38_k2 lin3e257_measured lin3xu2_core lin3xu2_enter lin3xu2_row.
Theorem high_land d x : let P:=dP d in
 wide d -> (2<=P)%nat -> (dh d<=P-1)%nat -> x mod mZ (dh d)=dc d -> RangeZG (dcl d) (P-1) (x-tollL P+tollL (P-1)) ->
 0<=UKg (P-1)-UKg P+x /\ LandG (dcl d) (P-1) (Z.to_N (UKg (P-1)-UKg P+x)).
Proof.
 intros P W P2 H R B. replace (UKg (P-1)-UKg P+x) with (UKg (P-1)-(UKg P-x)) by ring.
 exact (lower_landing d x (P-1) W ltac:(unfold leanAt;fold P;split;[lia|split;[exact H|exact (conj R B)]])).
Qed.
(* any row whose frame has the root's scale and residue (rows of lin3e257_measured.lowD) *)
Theorem cascade_low ka w r rs g R j :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+j<P)%nat -> lin3xd0_row.shortScan d r rs -> x mod mZ (dh d)=dc d -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (cascadeBack P j x g R).
Proof.
 intros d P x K J Scan Md On Fee. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (cascade_row d r rs g R j Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fee).
Qed.
Theorem high_low ka w r rs g R i :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+S i<P)%nat -> highScan d r rs -> x mod mZ (dh d)=dc d -> onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (highBack P i x g R).
Proof.
 intros d P x K J Scan Md On Fee. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (high_row d r rs g R i Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fee).
Qed.
Theorem lean_low ka w r rs g R i :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+S i<P)%nat -> highScan d r rs -> x mod mZ (dh d)=dc d -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (leanBack P i x g R).
Proof.
 intros d P x K J Scan Md On Fell. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (lean_row d r rs g R i Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fell).
Qed.
End lin3xu2_inst.
