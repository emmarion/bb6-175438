(* 47 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import c0_to_c0_closure d31_to_e16_pi e115_to_e362_gate e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e208_to_e371_end
 e213_to_e220_choice e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e267_to_e581_range e272_to_e501_sheet e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e30_to_e40_chk e354_to_e490_anchor e36_to_e78_old e38_to_e579_speed e38_to_e772_index
 e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow e481_to_e597_fixed e488_link_to_link e492_to_e500_up e493_to_e497_balance e499_to_e512_hit
 e506_cycle_to_wipe e506_to_e508_land e509_amount_to_merge e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e252_class.
Import Znumtheory Zpow_facts lin3e9_inv lin3e27_geo lin3e34_tr lin3e252_amount lin3e252_range lin3e92_crossz lin3e40_w4 lin3e41_fin lin3e39_inst.
Local Open Scope Z_scope.
Lemma fourth_class ka u : (3<=ka)%nat ->
 (mZ (ka+9) | vL lam3 (kap3K ka) u) ->
 budget4 ka u mod mZ (ka+9)=c4h ka.
Proof.
 intros K H.
 pose proof (hres4_T ka K) as E.
 pose proof (mZ_pos (ka+9)) as M.
 apply Z.mod_divide in E;[|lia].
 apply div_mod_eq;[exact M| |unfold c4h;apply Z.mod_mod;lia].
 apply (Gauss _ (lamT 2-1)).
 2:{ unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
   apply Zgcd_1_rel_prime. vm_compute. reflexivity. }
 - replace ((lamT 2-1)*(budget4 ka u-c4h ka)) with
    (vL (lamT 2) (kapT ka 2) (budget4 ka u)-(kapT ka 2+(lamT 2-1)*c4h ka))
      by (unfold vL;generalize (kapT ka 2),(budget4 ka u),(c4h ka),(lamT 2);intros;ring).
   apply Z.divide_sub_r;[|exact E]. rewrite (fourth_factor ka u K).
   apply Z.divide_mul_r. exact H.
Qed.
Definition allows4 ka r :=
 First (ka+9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) r [] /\
 capS (lamT 2) (kapT ka 2) (M4K ka) r [].
Theorem guard4 ka u : (3<=ka)%nat -> tiny4 ka u ->
 (mZ (ka+9) | vL lam3 (kap3K ka) u) -> allows4 ka (budget4 ka u).
Proof.
 intros K H E. destruct (fourth_range ka u K H) as ((B & D) & V).
 split;[exact (conj (fourth_class ka _ K E) (conj B V))|].
 unfold capS. cbn [length]. change (Z.of_nat 0) with 0.
 rewrite !Z.pow_0_r,!Z.mul_1_l. apply (vL_mono' _ (lamT_ge 2)). exact D.
Qed.
End lin3e252_class.

Module lin3e252_last.
Import Znumtheory Zpow_facts lin3e9_inv lin3e27_geo lin3e236_fresh lin3e252_poly lin3e92_crossz lin3e40_l3 lin3e39_inst lin3e243_affine lin3e244_cap
 lin3e229_last.
Local Open Scope Z_scope.
Lemma last4_eq ka r n x xs y :
 let k:=kap3K ka in let m:=length xs in
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 vL lam3 k (last (x::xs) 0)=
 muL lam3^Z.of_nat m * vL lam3 k (shift3 ka n r).
Proof.
 intros k m (((_ & _ & G & _) & _) & _ & _ & H).
 change (GeoL lam3 k (x::xs)) in G.
 change (shift3 ka (S m+n) r=lam3*x+k) in H.
 apply (proj1 (vL_aff lam3 lam3_ge _ _ _) ) in H.
 unfold k in H. rewrite shift_add,Nat2Z.inj_succ,Z.pow_succ_r in H by lia.
 fold k in H.
 rewrite <-Z.mul_assoc in H.
 apply Z.mul_reg_l in H;[|pose proof lam3_ge;lia].
 rewrite (Z.mul_comm _ (vL lam3 k _)).
 apply (Z.mul_reg_l _ _ (lam3^Z.of_nat m) ltac:(apply Z.pow_nonzero;pose proof lam3_ge;lia)).
 pose proof (geo_last _ _ _ _ G) as J. fold m in J. rewrite J. rewrite Z.mul_assoc,H,Z.mul_comm. reflexivity.
Qed.
Lemma fourth_digit ka r n x xs y j :
 let m:=length xs in
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 2*Z.of_nat j+2<=32*Z.of_nat n ->
 (mZ j | vL lam3 (kap3K ka) (last (x::xs) 0)).
Proof.
 intros m A H. rewrite (last4_eq _ _ _ _ _ _ A).
 apply Z.divide_mul_r.
 replace n with (n+0)%nat at 1 by lia. rewrite shift_add.
 apply Z.divide_mul_l. rewrite mZ_2.
 eapply Z.divide_trans with (2^(32*Z.of_nat n)).
 - exists (2^(32*Z.of_nat n-(2*Z.of_nat j+2))). rewrite <-Z.pow_add_r by lia. f_equal;lia.
 - rewrite Z.pow_mul_r by lia.
   assert (E:lam3=81149487351855282289549413598155481*2^32) by (rewrite lam3_num;reflexivity).
   rewrite E,Z.pow_mul_l by lia. apply Z.divide_mul_r. reflexivity.
Qed.
End lin3e252_last.

Module lin3e252_tiny.
Import Znumtheory Zpow_facts lin3e27_geo lin3e34_tr lin3e236_fresh lin3e236_deposit lin3e252_amount lin3e252_poly lin3e252_formula lin3e252_range
 lin3e40_l3 lin3e39_inst lin3e243_affine lin3e243_range lin3e244_cap lin3e252_class lin3e38_lvl lin3e252_last.
Local Open Scope Z_scope.
Lemma mu_power4 m :
 muL lam3 ^ Z.of_nat m <= lam3 ^ Z.of_nat (2*m).
Proof.
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
 apply Z.pow_le_mono_l. unfold muL. rewrite lam3_num. lia.
Qed.
Lemma reserve4 A k x M :
 0<=x -> 1<=k -> M<=A -> lam3^10*vL lam3 k x<=vL lam3 k M ->
 2^1100*vL lam3 k x<=A.
Proof.
 unfold vL. rewrite lam3_num. lia.
Qed.
Lemma last4_small ka r h n x xs y :
 let m:=length xs in
 (3<=ka)%nat -> series3 ka r h -> (10+2*m+n<=h)%nat ->
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 tiny4 ka (last (x::xs) 0).
Proof.
 intros m K F L J. pose proof (last4_eq _ _ _ _ _ _ J) as E. fold m in E.
 destruct J as (((_ & Bounds & _ & _) & _) & _).
 set (a:=last (x::xs) 0) in *.
 assert (A:0<=a).
 { change (Forall (fun r=>lo3K ka<=r<=M3K ka) (x::xs)) in Bounds.
   rewrite Forall_forall in Bounds.
   assert (I:In a (x::xs)).
   { unfold a. clear. revert x. induction xs as [|b xs IH];intro x;[left;reflexivity|right;apply IH]. }
   specialize (Bounds a I). unfold lo3K in Bounds. lia. }
 pose proof (kap3_positive _ K) as B. split;[exact A|]. split;[exact B|].
 apply (reserve4 _ _ _ (M3K ka) A B).
 { unfold M3K. change (PL ka 2) with (front3 ka).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 ka)) ltac:(lia)). lia. }
 pose proof (proj2 (F _ L)) as C. unfold capS in C. cbn [length] in C.
 change (Z.of_nat 0) with 0 in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 replace (10+2*m+n)%nat with (10+(2*m+n))%nat in C by lia.
 rewrite (shift_add ka (2*m+n) 10 r),(shift_add ka n (2*m) r) in C.
 rewrite E. eapply Z.le_trans;[|exact C].
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof lam3_ge;lia|].
 apply Z.mul_le_mono_nonneg_r;[exact (proj2 (proj2 (proj1 (F n ltac:(lia)))))|].
 apply mu_power4.
Qed.
Theorem saved4_guard ka r h u rs y :
 (3<=ka)%nat -> rs<>[] -> series3 ka r h ->
 (10+length rs+u<=h)%nat -> (length rs<=u)%nat ->
 2*Z.of_nat (ka+9)+2<=32*Z.of_nat (u-length rs) ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 allows4 ka (budget4 ka (last rs 0)).
Proof.
 intros K R F L D B A.
 destruct rs as [|x xs];[contradiction|].
 set (n:=(u-length (x::xs))%nat) in *.
 replace u with (S (length xs)+n)%nat in A by (unfold n;cbn [length] in *;lia).
 apply guard4;[exact K| |exact (fourth_digit _ _ _ _ _ _ _ A B)].
 exact (last4_small ka r h n x xs y K F ltac:(cbv zeta;unfold n;cbn [length] in L,D |- *;lia) A).
Qed.
End lin3e252_tiny.

Module lin3e253_start.
Import lin3e236_fresh lin3e243_affine lin3e243_range lin3e244_cap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition seed4 ka r h u rs y :=
 rs<>[] /\ series3 ka r h /\ aligned3 ka (shift3 ka u r) (freshL rs y) /\
 length rs<=u /\ (2*Z.of_nat (ka+9)+2<=32*Z.of_nat (u-length rs))%Z.
End lin3e253_start.

Module lin3e254_affine.
Import lin3e27_geo lin3e252_link lin3e252_amount lin3e252_range lin3e252_poly lin3e39_inst lin3e39_link lin3e40_w4.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition shift4 ka n := Nat.iter n (scG (lamT 2) ((kapT ka 2))).
Definition origin4 ka n := Nat.iter n (next4 ka).
Lemma budget_next4 ka u : (3<=ka)%nat ->
 budget4 ka (next4 ka u)=scG (lamT 2) ((kapT ka 2)) (budget4 ka u).
Proof.
 intro K. apply (proj2 (vL_aff (lamT 2) (lamT_ge 2) _ _ _)).
 rewrite !fourth_factor by exact K.
 unfold next4. rewrite vL_T4G,<-lam4_eq.
 rewrite !Z.mul_assoc,(Z.mul_comm _ (lamT 2)),Z.mul_assoc. reflexivity.
Qed.
Local Opaque budget4 next4 scG kapT.
Lemma budget_shift4 ka n u : (3<=ka)%nat ->
 budget4 ka (origin4 ka n u)=shift4 ka n (budget4 ka u).
Proof.
 intro K. unfold origin4,shift4. induction n as [|n IH];[reflexivity|].
 change (budget4 ka (next4 ka (Nat.iter n (next4 ka) u)) =
   scG (lamT 2) ((kapT ka 2)) (Nat.iter n (scG (lamT 2) ((kapT ka 2))) (budget4 ka u))).
 rewrite (budget_next4 _ _ K). exact (f_equal _ IH).
Qed.
Lemma scaled_origin4 ka n u :
 vL lam3 (kap3K ka) (origin4 ka n u)=(lamT 2)^Z.of_nat n*vL lam3 (kap3K ka) u.
Proof.
 unfold origin4. induction n as [|n IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL lam3 (kap3K ka) (T4G lam3 (kap3K ka) (Nat.iter n (next4 ka) u)) =
     (lamT 2)^Z.of_nat (S n)*vL lam3 (kap3K ka) u).
   rewrite vL_T4G,<-lam4_eq,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma scale_price4 n : lamT 2^Z.of_nat n<=lam3^Z.of_nat (5*n).
Proof.
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
 apply Z.pow_le_mono_l. rewrite lam4_eq. unfold lamNext,muL. rewrite lam3_num. lia.
Qed.
End lin3e254_affine.

Module lin3e254_small.
Import lin3e27_geo lin3e34_tr lin3e236_fresh lin3e40_l3 lin3e38_lvl lin3e243_affine lin3e243_range lin3e244_cap lin3e236_deposit lin3e252_range
 lin3e252_tiny lin3e252_last lin3e252_poly lin3e39_inst lin3e40_w4 lin3e254_affine lin3e252_formula.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma origin4_pos ka j u : 0<=u -> 1<=kap3K ka -> 0<=origin4 ka j u.
Proof.
 intros U B. pose proof (scaled_origin4 ka j u) as E.
 pose proof (Z.pow_pos_nonneg (lamT 2) (Z.of_nat j) ltac:(pose proof (lamT_ge 2);lia) ltac:(lia)).
 generalize dependent (origin4 ka j u). intros x E.
 unfold vL in E. rewrite lam3_num in E. nia.
Qed.
Lemma scaled_small4 j ka r h n x xs y :
 let m:=length xs in
 (3<=ka)%nat -> series3 ka r h -> (10+5*j+2*m+n<=h)%nat ->
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 tiny4 ka (origin4 ka j (last (x::xs) 0)).
Proof.
 intros m K F L J. pose proof (last4_eq _ _ _ _ _ _ J) as E. fold m in E.
 destruct J as (((_ & Bounds & _ & _) & _) & _).
 set (a:=last (x::xs) 0) in *.
 assert (A:0<=a).
 { change (Forall (fun r=>lo3K ka<=r<=M3K ka) (x::xs)) in Bounds.
   rewrite Forall_forall in Bounds.
   assert (I:In a (x::xs)).
   { unfold a. clear. revert x. induction xs as [|b xs IH];intro x;[left;reflexivity|right;apply IH]. }
   specialize (Bounds a I). unfold lo3K in Bounds. lia. }
 pose proof (kap3_positive _ K) as B. pose proof (origin4_pos ka j a A B) as P.
 split;[exact P|]. split;[exact B|].
 apply (reserve4 _ _ _ (M3K ka) P B).
 { unfold M3K. change (PL ka 2) with (front3 ka).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 ka)) ltac:(lia)). lia. }
 pose proof (proj2 (F _ L)) as C. unfold capS in C. cbn [length] in C.
 change (Z.of_nat 0) with 0 in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 replace (10+5*j+2*m+n)%nat with (10+(5*j+(2*m+n)))%nat in C by lia.
 rewrite (shift_add ka (5*j+(2*m+n)) 10 r),(shift_add ka (2*m+n) (5*j) r),
   (shift_add ka n (2*m) r) in C.
 rewrite scaled_origin4,E. eapply Z.le_trans;[|exact C].
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof lam3_ge;lia|].
 apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;pose proof (lamT_ge 2);lia|apply scale_price4| |].
 - rewrite <-E. unfold vL. rewrite lam3_num. clear - A B a m;lia.
 - apply Z.mul_le_mono_nonneg_r;[exact (proj2 (proj2 (proj1 (F n ltac:(clear - L m;lia)))))|].
   apply mu_power4.
Qed.
End lin3e254_small.

Module lin3e254_series.
Import lin3e252_class lin3e252_amount lin3e252_last lin3e254_affine lin3e254_small lin3e253_start.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition series4 ka v j := forall b, (b<=j)%nat -> allows4 ka (shift4 ka b v).
Lemma seed_series ka r h u rs y j :
 (3<=ka)%nat -> seed4 ka r h u rs y -> (8+5*j+length rs+u<=h)%nat ->
 series4 ka (budget4 ka (last rs 0)) j.
Proof.
 intros K (R & F & A & D & B) L b T.
 rewrite <-budget_shift4 by exact K.
 destruct rs as [|x xs];[contradiction|].
 set (n:=(u-length (x::xs))%nat) in *.
 replace u with (S (length xs)+n)%nat in A by (unfold n;cbn [length] in *;lia).
 apply guard4;[exact K| |].
 - exact (scaled_small4 b ka r h n x xs y K F
    ltac:(cbv zeta;unfold n;cbn [length] in L,D |- *;lia) A).
 - rewrite scaled_origin4. apply Z.divide_mul_r. exact (fourth_digit _ _ _ _ _ _ _ A B).
Qed.
End lin3e254_series.

Module lin3e272_bounds.
Import lin3e34_tr lin3e27_geo lin3e39_inst lin3e40_w4 lin3e257_exit lin3e254_series lin3e254_affine lin3e251_deposit lin3e271_full.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma three_steps l k M b c e f :
 4<=l -> 0<=b -> c=l*b+k -> e=l*c+k -> f=l*e+k ->
 0<=vL l k b -> vL l k f<=vL l k M ->
 0<=b<=4*e-3*c /\ 0<=c<=M /\ 4*e-3*c<=M /\
 exitR l k e 1=4*e-3*c.
Proof.
 unfold vL. intros L B C E F U V.
 assert (A:b<=c) by nia.
 assert (D:c<=e) by nia.
 assert (G:4*e-3*c<=f) by nia.
 assert (H:f<=M) by nia.
 split;[lia|]. split;[lia|]. split;[lia|].
 unfold exitR,muL,vL. change (Z.of_nat 1) with 1. rewrite !Z.pow_1_r.
 replace ((l-1)*e+k) with (l*(e-c)) by nia.
 rewrite Z.mul_assoc, (Z.mul_comm (4*l-3) l),<-Z.mul_assoc.
 rewrite Z.mul_comm, Z.div_mul by lia.
 apply exact_quotient;[lia|]. nia.
Qed.
Definition fourth_out ka v := 4*shift4 ka 2 v-3*shift4 ka 1 v.
Local Opaque lin3e38_lvl.PL lin3e9_unit.KR lin3e9_inv.mZ lin3e9_unit.AP c4h kapT lin3e229_hit.hitValue lin3e229_hit.hitCost.
Lemma fourth_bounds ka v :
 series4 ka v 3 ->
 let c:=shift4 ka 1 v in let d:=fourth_out ka v in
 0<=v<=d /\ 0<=c /\ 4*c<=4^Z.of_nat (front4 ka) /\
 4*d<=4^Z.of_nat (front4 ka) /\
 exitR (lamT 2) (kapT ka 2) (shift4 ka 2 v) 1=d.
Proof.
 intros S0 c d.
 destruct (S0 0%nat ltac:(lia)) as ((_ & B & U) & _).
 assert (B0:0<=v) by (change (lo4K ka<=v) in B;unfold lo4K in B;lia).
 pose proof (proj2 (S0 3%nat ltac:(lia))) as V.
 unfold capS in V. cbn [length] in V. rewrite !Z.pow_0_r,!Z.mul_1_l in V.
 assert (L:4<=lamT 2) by (vm_compute;discriminate).
 destruct (three_steps (lamT 2) (kapT ka 2) (M4K ka) v c (shift4 ka 2 v) (shift4 ka 3 v) L B0
    eq_refl eq_refl eq_refl U V) as (A & [H J] & T & E).
 fold d in A,T,E.
 assert (M:4*M4K ka<=4^Z.of_nat (front4 ka)).
 { rewrite front_eq. unfold M4K. lia. }
 refine (conj A (conj H (conj _ (conj _ E)))).
 - exact (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ 4 ltac:(lia) J) M).
 - exact (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ 4 ltac:(lia) T) M).
Qed.
End lin3e272_bounds.

Module lin3e274_gap.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge lin3e34_tr lin3e227_upper lin3e230_cost lin3e38_sz lin3e42_fast lin3e214_end
 lin3e216_room lin3e230_tight lin3m2_ahalf lin3e251_deposit lin3e272_bounds lin3e254_series lin3e93_sweep.
Local Open Scope Z_scope.
Definition savedGap P x b :=
 let q:=(2*S P+2)%nat in
 Z.to_N (Z.of_nat b-4-(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
   psi (FE q tE) 0)-Z.of_nat (cOv q)).
Lemma saved_lower P x b :
 RegA P -> 4*x<=4^Z.of_nat P ->
 Z.of_nat b-3072*(p4 P*p4 P)<=thirdGap P (savedGap P x b).
Proof.
 intros D H.
 destruct (cost_child P D) as (_ & _ & C).
 pose proof (cost_merge _ _ D H) as M.
 assert (K:0<=KR P+tollL P).
 { unfold tollL. rewrite (KR_R P (proj1 D)),(UK_R P (proj1 D)).
   pose proof (L_A P (proj1 D)). pose proof (n_A P (proj1 D)).
   pose proof (A_big P (proj1 D)). lia. }
 unfold thirdGap,savedGap. cbv zeta. unfold MRof in M.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 lia.
Qed.
Lemma saved_margin P e b x :
 RegA P -> 4*x<=4^Z.of_nat P ->
 (P+P+7<=e)%nat -> p4 e<=3*Z.of_nat b ->
 p4 e<=8*thirdGap P (savedGap P x b).
Proof.
 intros R U L B.
 pose proof (saved_lower P x b R U).
 pose proof (compare_p4 _ _ L) as D. rewrite !p4plus in D.
 change (p4 7) with 16384 in D. lia.
Qed.
Lemma saved_fourth ka e v b :
 (3<=ka)%nat -> (front4 ka+front4 ka+7<=e)%nat -> p4 e<=3*Z.of_nat b ->
 series4 ka v 3 ->
 p4 e<=8*thirdGap (front4 ka) (savedGap (front4 ka) v b).
Proof.
 intros K L B S0.
 destruct (fourth_bounds ka v S0) as ([_ A] & _ & _ & D & _).
 exact (saved_margin (front4 ka) e b v (regA_PL ka 3 K) ltac:(lia) L B).
Qed.
End lin3e274_gap.

Module lin3e274_fee.
Import lin3e19_cert lin3e27_law lin3e34_tr lin3e229_hit lin3e230_cost lin3e237_value lin3e38_sz lin3e39_sz lin3e42_fast lin3e257_div lin3e20_zone
 lin3e213_train lin3e274_return lin3e274_gap lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope.
Definition overhead P v :=
 4+MRof P v+Z.of_nat (debc (2*P+3))+U16' P.
Lemma overhead_pos P v : RegA P -> 0<=v -> 0<overhead P v.
Proof.
 intros R V. destruct (cost_child P R) as (_ & U & _).
 destruct R as (A & C & _). pose proof (proj1 A) as B.
 unfold overhead,MRof. rewrite (psiE0_R P A C).
 pose proof (OG_R P A). pose proof (OGPE_R P A).
 pose proof (L_A P A). pose proof (n_A P A). pose proof (A_big P A).
 set (a:=4^Z.of_nat P) in *.
 assert (X:4*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Y:0<=128*a*v) by (apply Z.mul_nonneg_nonneg;lia).
 lia.
Qed.
Lemma exact_gap P v b : RegA P -> 0<thirdGap P (savedGap P v b) ->
 thirdGap P (savedGap P v b)=Z.of_nat b-overhead P v.
Proof.
 intros R H. destruct (cost_child P R) as (_ & U & _).
 unfold thirdGap,savedGap in H |- *. cbv zeta in H |- *.
 match goal with |- context [Z.of_N (Z.to_N ?z)] =>
   assert (T:0<=z) by
    (destruct z;cbn [Z.of_N Z.to_N] in H;lia) end.
 rewrite Z2N.id by exact T. unfold overhead,MRof. lia.
Qed.
Lemma bill_lower P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 2*p4 (Pnx P)+28*Z.of_nat P+81<=bill P x g/15.
Proof.
 intros R H. pose proof (price_floor P x g R H) as A. rewrite fourS in A.
 pose proof (proj2 (exact_fees P x g)) as B.
 destruct R as (C & _ & D).
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 unfold bill in B |- *. lia.
Qed.
End lin3e274_fee.

Module lin3e284_flow.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e283_test lin3e283_live lin3e283_turn lin3e283_request
 lin3e268_sizes lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint fields (q:nat) ka ds e A z Q top {struct q} :=
 match q with
 | 0=>top
 | S t=>fields t ka ds e A z (Q+1) (newFields ds e z Q (currentR ka A Q) top)
 end.
Definition charges q ka ds e A z Q top :=
 forall i,i<q -> canPay ds e z (Q+i) (currentR ka A (Q+i)) (fields i ka ds e A z Q top).
Lemma fields_add h q ka ds e A z Q top :
 fields (h+q) ka ds e A z Q top =
 fields q ka ds e A z (Q+h) (fields h ka ds e A z Q top).
Proof.
 revert Q top. induction h as [|h IH];intros Q top.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [Nat.add fields]. replace (Q+S h) with (Q+1+h) by lia. apply IH.
Qed.
Lemma charges_cut h q ka ds e A z Q top :
 charges (h+q) ka ds e A z Q top ->
 charges h ka ds e A z Q top /\
 charges q ka ds e A z (Q+h) (fields h ka ds e A z Q top).
Proof.
 intro P. split;intros i L.
 - apply P. lia.
 - specialize (P (h+i) ltac:(lia)). rewrite fields_add,Nat.add_assoc in P. exact P.
Qed.
Definition PaidSpan q :=
 forall n irr l Rt v x u y a j w A b m s Q top c look,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s+1 ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> charges q ka ds (p m) A z Q top ->
 DatedInv n N l Rt ds A z Q top c ->
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt (shelf d f p (after_due m b s (Q+q))) A z (Q+q)
   (fields q ka ds (p m) A z Q top) dst.
Local Opaque cntA higher due canPay DatedInv.
Theorem one_span : PaidSpan 1.
Proof.
 intros n irr l Rt v x u y a j w A b m s Q top c look ka N d f p ds z B L M U _ W J C H.
 specialize (C 0 (le_n 1)). rewrite Nat.add_0_r in C.
 assert (K:after_due m b s (Q+1)<=extraCount b (Q+1)).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+1)).
   - replace Q with (due m b s) by lia. apply due_capacity.
   - exact (Nat.le_trans _ _ _ M (extra_mono b Q (Q+1) ltac:(lia))). }
 pose proof (shelf_ok n irr (Q+1) A b a j w v x u y _ K J) as D.
 pose proof (due_step d f p m A b s Q (currentR ka A Q) top L ltac:(lia) C) as E.
 cbv zeta in D,E. fold ka d f p in D. rewrite <-E in D |- *.
 exact (proj2 (dated_turn n N l Rt (ka+5) (ka+6) v (f::map p (seq 0 m))
    (p m) A z Q top c look B D W J C H)).
Qed.
End lin3e284_flow.

Module lin3e285_index.
Import lin3e258_forecast lin3e259_index lin3e263_age lin3e259_origin lin3e259_block lin3e283_age lin3e283_test lin3e284_flow lin3e273_local.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint history i ds e z Q (F:nat->Z) top {struct i} :=
 match i with
 | 0=>top
 | S j=>newFields ds e z (Q+j) (F j) (history j ds e z Q F top)
 end.
Definition payable_at q ds e z Q (F:nat->Z) top :=
 forall i,i<q -> canPay ds e z (Q+i) (F i) (history i ds e z Q F top).
Definition feed ka A Q i := currentR ka A (Q+i).
Local Opaque newFields canPay currentR.
Lemma root_history i ka ds e A z Q top :
 history i ds e z Q (feed ka A Q) top=fields i ka ds e A z Q top.
Proof.
 induction i as [|i IH];[reflexivity|].
 replace (S i) with (i+1) at 2 by lia. rewrite fields_add.
 cbn [history]. rewrite IH. reflexivity.
Qed.
Local Opaque fields.
Lemma root_charges q ka ds e A z Q top :
 payable_at q ds e z Q (feed ka A Q) top <-> charges q ka ds e A z Q top.
Proof.
 split;intros C i L;specialize (C i L).
 - rewrite root_history in C. unfold feed in C. exact C.
 - rewrite root_history. unfold feed. exact C.
Qed.
Definition ready_date z Q := Q mod 4=0 /\ lost z<=Q/4.
Lemma clock_position Q i j :
 Q mod 4=0 -> j<4 -> clockAt (Q+(4*i+j))=j.
Proof.
 intros E H. unfold clockAt. replace (Q+(4*i+j)) with ((Q+j)+i*4) by lia.
 rewrite Nat.mod_add by lia. rewrite Nat.add_mod by lia. rewrite E.
 rewrite Nat.add_0_l,Nat.mod_mod by lia. apply Nat.mod_small. exact H.
Qed.
Lemma upper_position z Q i :
 ready_date z Q -> age z (Q+(4*i+3))=age z Q+i.
Proof.
 intros [C L]. unfold age.
 pose proof (Nat.div_mod Q 4 ltac:(lia)).
 replace (Q+(4*i+3)) with (3+(Q/4+i)*4) by lia.
 rewrite Nat.div_add by lia. change (3/4) with 0. lia.
Qed.
Definition lower_fields d z Q r :=
 recover d (clockAt Q) (countAt (source z) Q) r.
Definition pass_up d z Q (F:nat->Z) i :=
 let t:=4*i+3 in forecast d (F t) (lower_fields d z (Q+t) (F t)).
Definition lower_cost q d z Q (F:nat->Z) :=
 forall i,i<q -> payable d (F i) (lower_fields d z (Q+i) (F i)).
End lin3e285_index.

Module lin3e285_recover.
Import lin3e255_tick lin3e257_gate lin3e257_forget lin3e259_origin lin3e259_block lin3e228_free lin3e228_loop lin3e227_relay lin3e257_measured
 lin3e259_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque outR originG balanceAt.
Lemma phase_run ka w A Q h i :
 let d:=lowD ka w in let r:=currentR ka A Q in
 3<=ka -> 2<=A -> window ka (indexAt A Q) (waitingAt A Q) h -> i<=h ->
 forall v, priorR d i (currentR ka A (Q+i))=r /\
 fst (atR d i (r,v))=currentR ka A (Q+i).
Proof.
 intros d r K HA W. induction i as [|i IH];intros B v.
 - rewrite Nat.add_0_r. split;reflexivity.
 - destruct (IH ltac:(lia) v) as [P T].
   assert (E:currentR ka A (Q+S i)=scaleR d (currentR ka A (Q+i))).
   { pose proof (proj1 (window_checks _ _ _ _ K W i ltac:(lia))) as C.
     replace (indexAt A Q+8*i) with (indexAt A (Q+i)) in C by (unfold indexAt,pairsAt;lia).
     replace (waitingAt A Q+2*i) with (waitingAt A (Q+i)) in C by (unfold waitingAt;lia).
     unfold currentR.
     replace (indexAt A (Q+S i)) with (nextEight (indexAt A (Q+i))) by (unfold indexAt,pairsAt,nextEight;lia).
     replace (waitingAt A (Q+S i)) with (twoExtra (waitingAt A (Q+i))) by (unfold waitingAt,twoExtra;lia).
     exact (next_value _ _ _ K C). }
   rewrite E. split;[rewrite prior_scale by exact (root_ok ka _ _ _ K);exact P|].
   change (scaleR d (fst (atR d i (r,v)))=scaleR d (currentR ka A (Q+i))). rewrite T. reflexivity.
Qed.
End lin3e285_recover.

Module lin3e287_clock.
Import lin3e259_index lin3e263_age lin3e283_age lin3e283_request lin3e284_period lin3e285_index.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint on_time n z Q :=
 match n with
 | 0=>clockAt Q=0 /\ source (over z)=created /\ age z (Q+4)=1
 | S k=>ready_date z Q /\ on_time k (over z) (age z Q)
 end.
Lemma created_dates m :
 on_time m (Stamp created m 1) (4^(S m)).
Proof.
 induction m as [|m IH];[repeat split;reflexivity|].
 replace (4^S (S m)) with (4^S m*4) by (rewrite (Nat.pow_succ_r' 4 (S m));lia).
 split.
 - split;[rewrite Nat.mod_mul by lia;reflexivity|apply Nat.le_0_l].
 - rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
   change (omitted created) with 0. rewrite Nat.sub_0_r. exact IH.
Qed.
Theorem cycle_dates A b m :
 on_time (S m) (delayed A b m 1) (16*b+cycle_length m).
Proof.
 unfold cycle_length. replace (16*b+4^S (S m)) with ((b+4^m)*4*4)
    by (rewrite !Nat.pow_succ_r';lia).
 split.
 - split;[rewrite Nat.mod_mul by lia;reflexivity|apply Nat.le_0_l].
 - unfold delayed. rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
   change (omitted (established A 1 b)) with 0. rewrite Nat.sub_0_r.
   change (on_time m (Stamp (established (A/4) 0 b) m 1) ((b+4^m)*4)).
   destruct m as [|m].
   + split;[unfold clockAt;rewrite Nat.mod_mul by lia;reflexivity|].
     split;[reflexivity|]. unfold age.
     change (lost (Stamp (established (A/4) 0 b) 0 1)) with (b+1).
     replace ((b+4^0)*4+4) with ((b+2)*4) by (change (4^0) with 1;lia).
     rewrite Nat.div_mul by lia. lia.
   + split.
     * split;[rewrite Nat.mod_mul by lia;reflexivity|].
       rewrite Nat.div_mul by lia. change (b+0<=b+4^S m). lia.
     * rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
       change (omitted (established (A/4) 0 b)) with b.
       rewrite Nat.add_comm,Nat.add_sub. exact (created_dates m).
Qed.
Lemma first_date n z Q : on_time n z Q -> clockAt Q=0.
Proof. destruct n;[intros [E _]|intros [[E _] _]];exact E. Qed.
End lin3e287_clock.

Module lin3e287_feed.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e258_forecast lin3e259_index lin3e259_linked lin3e259_shape lin3e258_scale
 lin3e263_scheme lin3e263_rule lin3e283_age lin3e273_local lin3e285_index lin3e257_jump lin3e287_single lin3e287_orbit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition affine_feed q d r (F:nat->Z) := forall i,i<q -> F i=affineAt d r i.
Local Opaque atR affineAt betweenD payable lin3e259_origin.recover forecast.
Lemma read_orbit d e s r u z Q i x :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> row_paid d r (brief s) i -> x=affineAt d r i ->
 let v:=atR d i (r,brief s) in
 x=fst v /\ lower_fields d z (Q+i) x=snd v /\
 (fullAt (Q+i)=true -> payable d x (snd v) ->
    forecast d x (snd v)=affineAt e u (i/4)).
Proof.
 intros D V K J H F B A C P X v.
 destruct (orbit d e s r u _ Q i D V K J H F B A C P) as (t & T & R & U & Y & E).
 assert (Eq:x=fst v) by exact (eq_trans X (eq_sym (balance_index d r _ i (proj1 (proj2 D))))).
 split;[exact Eq|]. rewrite Eq. fold v in R,E.
 split.
 - pose proof (proj1 (linked_summary _ _ _ _ _ D K U R)) as L.
   destruct Y as (_ & a & b). rewrite brief_phase in a. rewrite marker_brief in b.
   rewrite a,b in L. exact (eq_trans L E).
 - intros G. rewrite <-E. intro M. exact (proj1 (single_row _ _ _ _ _ _ _ D K J T R U Y M) G).
Qed.
Lemma cost_equiv d e s r u z Q q F :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> affine_feed q d r F ->
 (lower_cost q d z Q F <-> row_paid d r (brief s) q).
Proof.
 intros D V K J H R B A C M.
 split.
 - intro L. induction q as [|q IH];[intros i I0;lia|].
   assert (P:row_paid d r (brief s) q).
   { apply IH;intros i I0;[apply M|apply L];lia. }
   intros i I0. destruct (Nat.eq_dec i q) as [->|N];[|exact (P i ltac:(lia))].
   destruct (read_orbit d e s r u z Q q _ D V K J H R B A C P (M q (le_n _))) as [X [Y _]].
   specialize (L q (le_n _)). rewrite Y,X in L. exact L.
 - intros P i I0.
   destruct (read_orbit d e s r u z Q i _ D V K J H R B A C
      (fun j L=>P j ltac:(lia)) (M i I0)) as [X [Y _]].
   rewrite Y,X. exact (P i I0).
Qed.
Theorem upper_feed d e s r u z Q q F :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> affine_feed (4*q) d r F ->
 row_paid d r (brief s) (4*q) -> affine_feed q e u (pass_up d z Q F).
Proof.
 intros D V K J H R B A C M P i I0.
 set (j:=4*i+3). assert (L:j<4*q) by (unfold j;lia).
 destruct (read_orbit d e s r u z Q j _ D V K J H R B A C (fun k U=>P k ltac:(lia))
    (M j L)) as (X & Y & W).
 assert (T:fullAt (Q+j)=true).
 { unfold fullAt,j. rewrite clock_position by (try exact C;lia). reflexivity. }
 assert (N:j/4=i).
 { unfold j. replace (4*i+3) with (3+i*4) by lia. rewrite Nat.div_add by lia. reflexivity. }
 unfold pass_up. fold j. cbv zeta. rewrite N in W. rewrite Y. apply W;[exact T|rewrite X;exact (P j L)].
Qed.
End lin3e287_feed.

Module lin3e287_test.
Import lin3e41_tow lin3e257_forget lin3e261_pay lin3e263_age lin3e259_origin lin3e283_age lin3e287_limit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition first_input d z Q r :=
 incoming d 0 (countAt (source z) Q) r.
Definition start_fields d z Q r :=
 recover d 0 (countAt (source z) Q) r.
Definition open_row d e r v :=
 let x:=atR d 3 (r,v) in prices d 1 r v /\ birthOK d e (fst x) (snd x).
Fixpoint row_tail n (D:nat->ldat) :=
 match n with
 | 0=>[]
 | S k=>D 1::row_tail k (fun i=>D (S i))
 end.
Local Opaque lin3e258_forecast.forecast incoming recover prices birthOK.
End lin3e287_test.

Module lin3e287_level.
Import lin3e41_tow lin3e41_fin lin3e255_tick lin3e257_forget lin3e259_block lin3e228_loop lin3e268_profile lin3e257_measured lin3e285_index
 lin3e257_jump lin3e287_feed lin3e287_test lin3e285_recover.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition profile (d f:ldat) (p:nat->ldat) i :=
 match i with 0=>d | 1=>f | S (S j)=>p j end.
Lemma mapped_tail m D p k :
 (forall i,D (S i)=p (k+i)) ->
 row_tail m D=map p (seq k m).
Proof.
 revert D k. induction m as [|m IH];intros D k E;[reflexivity|].
 cbn [row_tail seq map]. rewrite E,Nat.add_0_r. f_equal.
 apply IH. intro i. rewrite E. rewrite Nat.add_succ_r. reflexivity.
Qed.
Lemma profile_tail m d f p : row_tail (S m) (profile d f p)=f::map p (seq 0 m).
Proof.
 cbn [row_tail]. f_equal. apply mapped_tail. intro i. reflexivity.
Qed.
Lemma initial_feed ka w A Q look q :
 3<=ka -> 2<=A -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 affine_feed q (lowD ka w) (currentR ka A Q) (feed ka A Q).
Proof.
 intros K B W i L. unfold feed.
 rewrite <-(balance_index (lowD ka w) _ (stub 0 0) i
    (proj1 (proj2 (root_ok ka (ka+5) (ka+6) w K)))).
 symmetry. exact (proj2 (phase_run ka w A Q _ i K B W ltac:(lia) (stub 0 0))).
Qed.
Definition table_at ka v x u y a j w :=
 profile (lowD ka v) (d3K ka x u y) (higher ka a j w).
Local Opaque higher lin3e284_flow.fields lin3e227_relay.balanceAt lin3e284_flow.charges history payable_at TowD lin3e34_tr.First
 lin3e258_scale.fixedClass affine_feed TInv lin3e257_budget.betweenD lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e137_cnt.cntA.
End lin3e287_level.

Module lin3e288_row.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index lin3e258_scale lin3e257_counts lin3e263_scheme lin3e257_jump
 lin3e257_peak lin3e287_orbit lin3e287_limit lin3e288_lifts lin3e288_class lin3e288_group.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition endpoints d q r v :=
 (sizeTest d (jumpR d r v (4*q-1))<=dM d)%Z /\ collision d (jumpR d r v 3).
Lemma first_price d q r v : 0<q -> prices d q r v -> endpoints d q r v.
Proof. intros Q [P H]. exact (conj P (H 0 Q)). Qed.
Local Opaque lin3e273_local.payable sizeTest atR jumpR valid_exit collision.
Theorem endpoint_prices d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> 0<q -> regular d -> gates d ->
 (prices d q r (brief s) <-> endpoints d q r (brief s)).
Proof.
 intros D E K J H R B A C P W F.
 split;[apply first_price;exact P|].
 pose proof (input_nonneg _ _ _ D H R) as N.
 pose proof (proj1 (proj2 D)) as L.
 assert (Z0:phaseR (brief s)=0) by exact (eq_trans (proj1 (proj2 A)) C).
 intros [M I0]. rewrite jump_exact in M,I0 by exact L.
 apply (proj1 (price_equiv d r (brief s) q L N Z0 P)).
 assert (All:forall k,k<=4*q -> row_paid d r (brief s) k).
 { induction k as [|k IH];intros G i U;[lia|].
   specialize (IH ltac:(lia)).
   destruct (Nat.eq_dec i k) as [->|V];[|exact (IH i ltac:(lia))].
   assert (Cap:forall t,t<=k -> (sizeTest d (atR d t (r,brief s))<=dM d)%Z)
     by (intros t Y;exact (Z.le_trans _ _ _ (peak d (r,brief s) t (4*q-1) L N ltac:(lia)) M)).
   apply pay_split. split;[exact (Cap k (le_n _))|].
   apply at_collision. rewrite phase_at,Z0,Nat.add_0_l. intro X.
   assert (Bounds:forall t,t<=k -> valid_exit d (sizeTest d (atR d t (r,brief s)))).
   { intros t T.
     destruct (orbit d e s r u mode Q t D E K J H R B A C (fun j Y=>IH j ltac:(lia)))
       as (a & V & Y & _ & _ & Z1).
     specialize (Cap t T). set (p:=atR d t (r,brief s)) in *.
     rewrite (surjective_pairing p),<-Z1 in Cap |- *. exact (valid_size _ _ _ D V Y Cap). }
   pose proof (Nat.div_mod k 4 ltac:(lia)).
   destruct (k/4) as [|j] eqn:Eq.
   - replace k with 3 by lia. exact I0.
   - assert (T:4*S j+3=k) by lia.
     rewrite <-T. apply next_collision;try assumption.
     + intros t Y. exact (Bounds t ltac:(lia)).
     + exact (proj2 (proj1 (pay_split _ _) (IH (4*j+3) ltac:(lia)))).
 }
 exact (All _ (le_n _)).
Qed.
End lin3e288_row.

Module lin3e288_table.
Import lin3e41_tow lin3e283_age lin3e288_lifts lin3e288_class lin3e287_test lin3e288_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition uniform n (D:nat->ldat) :=
 forall i,i<n -> regular (D i) /\ gates (D i).
Fixpoint checks_at n (D:nat->ldat) z Q r v {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>open_row d (D 1) r v
 | S k=>endpoints d (4^S k) r (start_fields d z Q r) /\
         checks_at k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) v
 end.
Lemma both_tests (A B C D:Prop) :
 (A <-> B) -> (C <-> D) -> (A /\ C <-> B /\ D).
Proof. tauto. Qed.
Local Opaque endpoints lin3e287_limit.prices lin3e259_origin.incoming lin3e259_origin.recover lin3e257_budget.betweenD lin3e258_scale.fixedClass
 regular gates.
End lin3e288_table.

Module lin3e289_part.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index lin3e258_scale lin3e257_counts lin3e263_scheme lin3e257_jump
 lin3e257_peak lin3e287_orbit lin3e287_limit lin3e288_lifts lin3e288_class lin3e288_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition maximum d q r v :=
 0<q -> (sizeTest d (jumpR d r v (q-1))<=dM d)%Z.
Definition partial d q r v :=
 maximum d q r v /\ (4<=q -> collision d (jumpR d r v 3)).
Local Opaque sizeTest jumpR atR collision lin3e273_local.payable.
Lemma earlier d q r v :
 LvD d -> nonneg d (r,v) -> maximum d q r v ->
 forall i,i<q -> (sizeTest d (atR d i (r,v))<=dM d)%Z.
Proof.
 intros D H M i B. specialize (M ltac:(lia)).
 pose proof (proj1 (proj2 D)) as L. rewrite jump_exact in M by exact L.
 exact (Z.le_trans _ _ _ (peak d _ i (q-1) L H ltac:(lia)) M).
Qed.
Lemma partial_needed d q r v :
 LvD d -> row_paid d r v q -> partial d q r v.
Proof.
 intros D P. pose proof (proj1 (proj2 D)) as L.
 split;intro H;rewrite jump_exact by exact L.
 - exact (proj1 (proj1 (pay_split _ _) (P (q-1) ltac:(lia)))).
 - exact (proj2 (proj1 (pay_split _ _) (P 3 H))).
Qed.
Theorem partial_row d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> regular d -> gates d ->
 (row_paid d r (brief s) q <-> partial d q r (brief s)).
Proof.
 intros D E K J H R B A C W F. split;[apply partial_needed;exact D|].
 pose proof (input_nonneg _ _ _ D H R) as N.
 pose proof (proj1 (proj2 D)) as L.
 assert (Z0:phaseR (brief s)=0) by exact (eq_trans (proj1 (proj2 A)) C).
 intros [M First] i I0. apply pay_split.
 pose proof (earlier d q r _ D N M) as Cap. split;[exact (Cap i I0)|].
 apply at_collision. rewrite phase_at,Z0,Nat.add_0_l. intro X.
 pose proof (Nat.div_mod i 4 ltac:(lia)).
 set (p:=S (i/4)).
 assert (P:0<p) by (unfold p;lia).
 assert (Eq:4*p-1=i) by (unfold p;lia).
 assert (T:endpoints d p r (brief s)).
 { split;[rewrite Eq,jump_exact by exact L;exact (Cap i I0)|apply First;lia]. }
 pose proof (proj2 (endpoint_prices _ _ _ _ _ _ _ p D E K J H R B A C P W F) T) as U.
 exact (proj2 (proj1 (pay_split _ _) (proj2 (price_equiv _ _ _ p L N Z0 P) U i ltac:(lia)))).
Qed.
End lin3e289_part.

Module lin3e289_lower.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e259_index lin3e258_scale lin3e263_scheme lin3e283_age lin3e285_index lin3e257_jump lin3e287_feed
 lin3e287_test lin3e288_lifts lin3e288_class lin3e289_part.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque partial lower_cost.
Theorem lower_partial d e s r u z Q q F :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> regular d -> gates d -> affine_feed q d r F ->
 (lower_cost q d z Q F <-> partial d q r (brief s)) /\
 (partial d q r (brief s) -> affine_feed (q/4) e u (pass_up d z Q F)).
Proof.
 intros D E K J H R B A C W G M.
 pose proof (partial_row d e s r u _ Q q D E K J H R B A C W G) as T.
 rewrite (cost_equiv _ _ _ _ _ _ _ _ _ D E K J H R B A C M).
 split;[exact T|]. intro P.
 pose proof (proj2 T P) as V.
 assert (Bound:4*(q/4)<=q) by (pose proof (Nat.div_mod q 4 ltac:(lia));lia).
 apply (upper_feed d e s r u z Q (q/4) F D E K J H R B A C).
 - intros i I0. apply M. lia.
 - intros i I0. apply V. lia.
Qed.
Fixpoint synced n z Q q :=
 match n with
 | 0=>clockAt Q+q<4
 | S k=>ready_date z Q /\ synced k (over z) (age z Q) (q/4)
 end.
Fixpoint cost_at n (D:nat->ldat) z Q r v q {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>maximum d q r v
 | S k=>partial d q r (start_fields d z Q r) /\
         cost_at k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) v (q/4)
 end.
Fixpoint result_at n (D:nat->ldat) z Q r v q {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>snd (jumpR d r v q)
 | S k=>result_at k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) v (q/4)
 end.
End lin3e289_lower.

Module lin3e290_funds.
Import lin3e41_tow lin3e38_up lin3e257_exit lin3e257_budget lin3e257_link lin3e257_div lin3e229_hit lin3e230_cost lin3e273_local lin3e257_peak
 lin3e257_gate lin3e34_tr lin3e274_return lin3e271_full lin3e20_zone lin3e213_train lin3e288_lifts lin3e288_class lin3e274_fee lin3e290_route
 lin3e290_train.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque hitValue train_cost hitCost lin3e273_merge.gate thirdGap bill token outR.
Lemma train_lands d b c x :
 LvD d -> regular d -> gates d ->
 valid_exit d b -> valid_exit d c -> valid_exit d x -> b<=x ->
 lin3e273_local.landing d x (train_cost (dP d) b c).
Proof.
 intros D (R & W & J) F [B B0] [C C0] [_ X] H.
 pose proof (max_width d D) as U.
 pose proof (train_price d b c D (proj1 B0) (proj1 C0)) as L.
 destruct (hit_band (dP d) b c x (proj1 R) (conj (proj1 B0) H) (proj1 C0)
    ltac:(clear - B C C0 U;lia) ltac:(clear - U X;lia)) as [P Y].
 pose proof (apply_gates d _ J P F (residueY d b c x W B C)) as K.
 rewrite <- (hit_closed _ _ _ _ (proj1 R)),<-L in P,Y,K.
 exact (conj P (conj Y K)).
Qed.
Theorem linked_funds d e rs G g gf u r :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=last (newL P r rs) 0 in
 LvD d -> LvD e -> ChD d e -> regular d -> gates d ->
 InvLd d s -> Firstd d r rs -> betweenD d e s u -> roomR d r (length rs) ->
 funds d x g gf /\ thirdGap P gf=u+bill P x g/15.
Proof.
 intros s P x D E J W F H R B C.
 destruct (linked_train d e rs G g gf u r D B R C) as (b & c & V & T & L & M).
 pose proof (last_valid d rs r D (proj1 H) R C) as A.
 assert (K:lin3e273_local.landing d x g) by (rewrite M;exact (train_lands _ _ _ _ D W F V T A L)).
 pose proof (proj1 (proj2 K)) as U.
 pose proof (return_reserve _ _ _ _ (proj1 W) (max_width d D) (proj1 (proj2 A)) U) as Y.
 assert (I0:initialD d e s ([],0%N,None,None) u) by exact (conj B I).
 pose proof (proj1 (routed d e rs G g gf _ r u D J I0 R C (proj1 Y))) as Eq.
 change (thirdGap P gf-bill P x g/15=u) in Eq.
 assert (Z0:0<=thirdGap P gf).
 { pose proof (bill_lower P x g (proj1 W) U).
   pose proof (incoming_nonnegative d e s u E B). pose proof (four_pos (Pnx P)). lia. }
 split;[exact (conj K (conj Z0 Y))|clear - Eq;lia].
Qed.
Theorem linked_payable d e s r u :
 LvD d -> LvD e -> ChD d e -> regular d -> gates d ->
 InvLd d s -> Firstd d r (rsOf s) -> betweenD d e s u ->
 (payable d r (brief s) <-> sizeTest d (r,brief s)<=dM d).
Proof.
 intros D E J W F H R B.
 destruct s as [[[rs G] [g|]] [gf|]];split;try exact (@proj1 _ _);intro M;split;try exact M;try exact I.
 set (s:=(rs,G,Some g,Some gf):lst) in *.
 pose proof (proj2 (scalar_room d s r D H R) M) as C.
 pose proof (proj1 (linked_funds d e rs G g gf u r D E J W F H R B C)) as P.
 change (funds d (outR d r (length rs)) g gf).
 assert (X:last (newL (dP d) r rs) 0=outR d r (length rs)) by exact (scalar_exit d s r D H R).
 rewrite <-X. exact P.
Qed.
End lin3e290_funds.

Module lin3e290_peak.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e263_age lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e257_jump
 lin3e257_peak lin3e287_single lin3e287_orbit lin3e257_gate lin3e288_lifts lin3e288_class lin3e289_part lin3e290_funds.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque localNext betweenD scaleR lin3e273_local.payable.
Lemma any_orbit d e s r u mode Q q :
 LvD d -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 row_paid d r (brief s) q ->
 let x:=atR d q (r,brief s) in
 exists t w, InvLd d t /\ Firstd d (fst x) (rsOf t) /\
 betweenD d e t w /\ dated mode (Q+q) (brief t) /\ brief t=snd x.
Proof.
 intros D K J H F B A. induction q as [|q IH];intro G.
 - exists s,u. rewrite Nat.add_0_r. exact (conj H (conj F (conj B (conj A eq_refl)))).
 - destruct (IH (fun i L=>G i ltac:(lia))) as (t & w & T & R & U & Y & E).
   pose proof (G q (le_n _)) as P. cbv zeta in P. rewrite <-E in P.
   destruct (single_row _ _ _ _ _ _ _ D K J T R U Y P)
       as (_ & post & T1 & R1 & U1 & M).
   exists post,(if fullAt (Q+q) then scaleR e w else w).
   split;[exact T1|]. split;[exact R1|]. split;[exact U1|]. rewrite M,E.
   split;[|reflexivity]. replace (Q+S q) with (Q+q+1) by lia.
   rewrite E in Y. apply dated_step. exact Y.
Qed.
Definition fits_at d mode Q r q :=
 0<q -> (outR d (affineAt d r (q-1)) (countAt mode (Q+(q-1)))<=dM d)%Z.
Lemma last_test d mode Q r v q :
 LvD d -> dated mode Q v -> (maximum d q r v <-> fits_at d mode Q r q).
Proof.
 intros D (A & C & M). unfold maximum,fits_at,sizeTest.
 pose proof (proj1 (proj2 D)) as L.
 rewrite jump_exact,balance_index,markers_at,C,M,marker_step by assumption.
 reflexivity.
Qed.
Local Opaque sizeTest atR maximum.
Theorem row_maximum d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 regular d -> gates d ->
 (row_paid d r (brief s) q <-> fits_at d mode Q r q).
Proof.
 intros D E K J H R B A W F. rewrite <-(last_test d mode Q r _ q D A).
 split;[intro X;exact (proj1 (partial_needed _ _ _ _ D X))|].
 intro M. pose proof (earlier d q r _ D (input_nonneg _ _ _ D H R) M) as Bound.
 assert (All:forall k,k<=q -> row_paid d r (brief s) k).
 { induction k as [|k IH];intros L i I0;[lia|].
   specialize (IH ltac:(lia)).
   destruct (Nat.eq_dec i k) as [->|N];[|exact (IH i ltac:(lia))].
   destruct (any_orbit d e s r u mode Q k D K J H R B A IH)
     as (t & w & T & Y & U & _ & Eq).
   specialize (Bound k L). set (x:=atR d k (r,brief s)) in *.
   rewrite (surjective_pairing x),<-Eq in Bound.
   cbv zeta. rewrite <-Eq.
   exact (proj2 (linked_payable _ _ _ _ _ D E J W F T Y U) Bound). }
 exact (All _ (le_n _)).
Qed.
End lin3e290_peak.

Module lin3e290_sizes.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale
 lin3e257_counts lin3e263_scheme lin3e283_age lin3e283_scheme lin3e287_test lin3e288_lifts lin3e288_class lin3e288_table lin3e289_part lin3e289_lower
 lin3e290_peak.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint sized n (D:nat->ldat) z Q r q {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>fits_at d (source z) Q r q
 | S k=>fits_at d (source z) Q r q /\
         sized k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) (q/4)
 end.
Lemma prefix_size d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> regular d -> gates d ->
 (partial d q r (brief s) <-> fits_at d mode Q r q).
Proof.
 intros D E K J H R B A C W F.
 rewrite <-(partial_row d e s r u mode Q q D E K J H R B A C W F).
 exact (row_maximum d e s r u mode Q q D E K J H R B A W F).
Qed.
Local Opaque fits_at partial lin3e259_origin.incoming lin3e259_origin.recover betweenD fixedClass regular gates.
Theorem sizes_exact n (D:nat->ldat) z Q r v s t q :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> synced n z Q q -> uniform n D ->
 (cost_at n D z Q r v q <-> sized n D z Q r q).
Proof.
 revert D z Q r s t q. induction n as [|n IH];intros D z Q r s t q ds L K T R X W G.
 - destruct X as [B [_ <-]]. exact (last_test (D 0) (source z) Q r (brief s) q (proj1 L) B).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 (proj1 W)).
   cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct (G 0 ltac:(lia)) as [V F].
   cbn [cost_at sized]. rewrite (proj1 E),(proj2 E).
   apply both_tests.
   + exact (prefix_size (D 0) (D 1) s r u (source z) Q q
       (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V F).
   + exact (IH (fun i=>D (S i)) (over z) (age z Q) u b t (q/4)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) (fun i H=>G (S i) ltac:(lia))).
Qed.
End lin3e290_sizes.

Module lin3e290_tail.
Import lin3e41_tow lin3e283_age lin3e287_test lin3e290_peak lin3e290_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition remaining m (D:nat->ldat) z Q r q :=
 let u:=first_input (D 0) z Q r in
 match m with
 | 0=>True
 | S k=>sized k (fun i=>D (S (S i))) (over (over z)) (age (over z) (age z Q))
    (first_input (D 1) (over z) (age z Q) u) (q/4/4)
 end.
Local Opaque first_input.
Lemma drop_two m D z Q r q :
 fits_at (D 0) (source z) Q r q ->
 fits_at (D 1) (source (over z)) (age z Q) (first_input (D 0) z Q r) (q/4) ->
 (sized (S m) D z Q r q <-> remaining m D z Q r q).
Proof.
 intros F G. destruct m;cbn [sized remaining];tauto.
Qed.
End lin3e290_tail.

Module lin3e294_gate.
Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e263_age lin3e38_up lin3e257_gate lin3e257_budget lin3e273_local
 lin3e259_origin lin3e257_free lin3e257_peak lin3e263_rule lin3e259_linked lin3e257_counts lin3e263_tick lin3e259_shape lin3e258_scale lin3e288_table
 lin3e290_funds lin3e287_test.
Local Open Scope nat_scope.
Definition rise d mode Q r := incoming d 3 (countAt mode Q) r.
Fixpoint fits_below n (D:nat->ldat) mode Q r {struct n} :=
 match n with
 | 0=>True
 | S k=>(outR (D 0%nat) r (countAt mode Q)<=dM (D 0%nat))%Z /\
   fits_below k (fun i=>D (S i)) (older mode) (upperTime mode Q) (rise (D 0) mode Q r)
 end.
Fixpoint last_counter n (D:nat->ldat) mode Q r {struct n} :=
 match n with
 | 0=>r
 | S k=>last_counter k (fun i=>D (S i)) (older mode) (upperTime mode Q) (rise (D 0) mode Q r)
 end.
Definition edge_test n (D:nat->ldat) mode Q r top :=
 let u:=last_counter n D mode Q r in
 fits_below n D mode Q r /\ payable (D n) u top /\ last_test (D n) u top.
Local Opaque forecast incoming recover outR payable last_test.
Local Lemma last_S h D mode Q r : last_counter (S h) D mode Q r=last_counter h (fun i=>D (S i)) (older mode) (upperTime mode Q) (rise (D 0) mode Q r).
Proof. transitivity (ltac:(let t:=eval unfold last_counter in last_counter in exact t) (S h) D mode Q r);reflexivity. Qed.
Lemma edge_iff n (D:nat->ldat) mode Q r top s t e :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 timed ds (s::t) mode Q top -> uniform n D -> extra ds e mode Q=[e] ->
 (stop_checks ds mode Q r top <-> edge_test n D mode Q r top).
Proof.
 revert D mode Q r s t. induction n as [|n IH];intros D mode Q r s t ds L K T F X U Full.
 - unfold ds in Full. cbn [extra row_tail] in Full. destruct (fullAt Q) eqn:C;[|discriminate].
   unfold ds,edge_test. cbn [stop_checks row_tail valueAt last_counter fits_below].
   rewrite C. tauto.
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   unfold ds in Full. cbn [extra row_tail] in Full. destruct (fullAt Q) eqn:C;[|discriminate].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) F) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   cbv zeta in E. rewrite P,M in E.
   destruct (U 0 ltac:(lia)) as [W G].
   pose proof (linked_payable _ _ _ _ _ (proj1 L) (proj1 (proj2 (proj2 L))) J W G
     (proj1 T) F (proj1 Init)) as Pay.
   unfold sizeTest in Pay. cbn [fst snd] in Pay. rewrite marker_brief,M in Pay.
   pose proof (IH (fun i=>D (S i)) (older mode) (upperTime mode Q) u z t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Y (fun i I0=>U (S i) ltac:(lia)) Full) as V.
   unfold ds,edge_test. cbv zeta. rewrite last_S. cbn [stop_checks row_tail valueAt fits_below].
   rewrite C,(proj1 E).
   assert (R:rise (D 0) mode Q r=u).
   { unfold rise. unfold fullAt in C. apply Nat.eqb_eq in C. rewrite <-C. exact (proj2 E). }
   rewrite R.
   destruct (full_form _ _ _ A C) as (rs & B & g & gf & ->).
   assert (Link:payable (D 0) r (brief (rs,B,Some g,Some gf)) ->
     forecast (D 0) r (brief (rs,B,Some g,Some gf))=u).
   { exact (paid_forecast _ _ _ _ _ _ _ _ _ (proj1 L) J (proj1 T) F Init). }
   unfold edge_test in V.
   split.
   + intros (_ & H & Z0). rewrite (Link H) in Z0.
     destruct (proj1 V Z0) as (I0 & A1 & A2). exact (conj (conj (proj1 Pay H) I0) (conj A1 A2)).
   + intros ((H & I0) & A1 & A2). pose proof (proj2 Pay H) as B0.
     rewrite (Link B0). exact (conj eq_refl (conj B0 (proj2 V (conj I0 (conj A1 A2))))).
Qed.
End lin3e294_gate.

Module lin3e302_test.
Import lin3e27_geo lin3e41_tow lin3e257_gate lin3e257_exit lin3e263_age lin3e290_scale lin3e290_peak.
Local Open Scope Z_scope.
Definition fits_weight l C V n i :=
 muL l^Z.of_nat n * (l^Z.of_nat i*V) < l^Z.of_nat n * C.
Lemma div_strict a b x : 0<b -> (a/b<x <-> a<b*x).
Proof.
 intros B. split.
 - intro U. destruct (Z_lt_ge_dec a (b*x)) as [Y|N];[exact Y|].
   pose proof (Z.div_le_lower_bound a b x B ltac:(lia)). lia.
 - apply Z.div_lt_upper_bound;assumption.
Qed.
Lemma exact_fit l k M r n :
 2<=l -> (exitR l k r n<=M <->
   muL l^Z.of_nat n*vL l k r<l^Z.of_nat n*vL l k (M+1)).
Proof.
 intro L. unfold exitR.
 pose proof (Z.pow_pos_nonneg l (Z.of_nat n) ltac:(lia) ltac:(lia)) as P.
 rewrite <- (div_strict _ _ _ P).
 unfold vL at 3.
 rewrite <- (Z.lt_succ_r _ M),div_strict by lia. lia.
Qed.
Definition weight_ok d mode Q V q :=
 (0<q)%nat -> fits_weight (dlam d) (vL (dlam d) (dkap d) (dM d+1)) V
   (countAt mode (Q+(q-1))) (q-1).
Local Opaque muL vL lin3e257_jump.affineAt.
Theorem weight_criterion d mode Q r q :
 LvD d -> (fits_at d mode Q r q <->
   weight_ok d mode Q (vL (dlam d) (dkap d) r) q).
Proof.
 intro D. unfold fits_at,weight_ok,fits_weight,outR.
 rewrite (exact_fit _ _ _ _ _ (proj1 (proj2 D))),affine_value by exact D. reflexivity.
Qed.
End lin3e302_test.

Module lin3e302_limit.
Import lin3e27_geo lin3e41_tow lin3e302_pure lin3e263_age lin3e302_rise lin3e290_peak lin3e302_test lin3e302_positive.
Local Open Scope Z_scope.
Definition limit d mode Q q :=
 let l:=dlam d in let n:=countAt mode (Q+(q-1)) in
 (l^Z.of_nat n*vL l (dkap d) (dM d+1)-1) /
 (muL l^Z.of_nat n*l^Z.of_nat (q-1)).
Definition pull P l n H :=
 ((lamNext l*l^Z.of_nat n)*(H+1)-1) /
 (factor P l*muL l^Z.of_nat (n-1)).
Lemma limit_floor x a y : 0<a -> (a*x<y <-> x<=(y-1)/a).
Proof.
 intro H. split.
 - intro L. apply Z.div_le_lower_bound;lia.
 - intro L. pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) L).
   pose proof (Z.mul_div_le (y-1) a H). lia.
Qed.
Local Opaque vL lin3e257_jump.affineAt.
Lemma limit_test d mode Q r q :
 LvD d -> (0<q)%nat ->
 (fits_at d mode Q r q <-> vL (dlam d) (dkap d) r<=limit d mode Q q).
Proof.
 intros D H. rewrite weight_criterion by exact D.
 unfold weight_ok,fits_weight,limit. rewrite Z.mul_assoc.
 rewrite limit_floor.
 - tauto.
 - pose proof (proj1 (proj2 D)) as L.
   apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;try lia. unfold muL. lia.
Qed.
Theorem pull_exact P l n V H :
 2<=l -> (upward P l n V<=H <-> V<=pull P l n H).
Proof.
 intro L. unfold upward,pull.
 rewrite <- (Z.lt_succ_r _ H),div_strict.
 - apply limit_floor. apply Z.mul_pos_pos;[exact (factor_pos _ _ L)|].
   apply Z.pow_pos_nonneg;[unfold muL;lia|lia].
 - apply Z.mul_pos_pos;[pose proof (lamNext_ge _ L);lia|apply Z.pow_pos_nonneg;lia].
Qed.
End lin3e302_limit.

Module lin3e303_bound.
Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e283_age
 lin3e283_scheme lin3e287_clock lin3e287_test lin3e288_table lin3e290_sizes lin3e302_rise lin3e302_limit lin3e27_geo.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint tower_bound n (D:nat->ldat) z Q {struct n} : Z :=
 let d:=D 0 in let C:=limit d (source z) Q (4^S n) in
 match n with
 | 0=>C
 | S p=>Z.min C (pull (dP d) (dlam d) (countAt (source z) Q)
      (tower_bound p (fun i=>D (S i)) (over z) (age z Q)))
 end.
Local Opaque vL first_input lin3e257_budget.betweenD pull limit lin3e290_peak.fits_at upward Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub
 N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc
 lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Theorem single_bound n (D:nat->ldat) z Q r s t top :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> on_time n z Q ->
 (sized n D z Q r (4^S n) <->
   (vL (dlam (D 0%nat)) (dkap (D 0%nat)) r<=tower_bound n D z Q)%Z).
Proof.
 revert D z Q r s t. induction n as [|n IH];intros D z Q r s t ds L K T R X W.
 - exact (limit_test (D 0) (source z) Q r 4 (proj1 L) ltac:(lia)).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   assert (Inc:first_input (D 0) z Q r=u) by exact (proj2 E).
   assert (Y:4^S (S n)/4=4^S n).
   { rewrite (Nat.pow_succ_r' 4 (S n)),Nat.mul_comm,Nat.div_mul by lia. reflexivity. }
   pose proof (first_weight (D 0) (D 1) s r u (proj1 L) J (proj1 T) R (proj1 Init)
     (eq_trans (proj1 (proj2 B)) Z0)) as Transfer.
   rewrite M in Transfer.
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W)) as Next.
   cbn [sized tower_bound]. rewrite Y,Inc,Next,Transfer.
   rewrite Z.min_glb_iff.
   apply both_tests.
   + apply limit_test;[exact (proj1 L)|pose proof (Nat.pow_nonzero 4 (S (S n)) ltac:(lia));lia].
   + apply pull_exact. exact (proj1 (proj2 (proj1 L))).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP
 lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
End lin3e303_bound.

Module lin3e303_number.
Import lin3e38_lvl lin3e259_index lin3e263_age lin3e39_inst lin3e302_limit lin3e27_geo.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition row_mode A b i :=
 match i with 0=>established A 1 b | 1=>established (A/4) 0 b | _=>created end.
Definition row_date b i n :=
 (match i with 0=>16*b | 1=>4*b | _=>0 end)+4^S n.
Definition marks A b i n :=
 match i with 0=>A-2+8*b+2*4^n | 1=>A/4-2+2*b+2*4^n | _=>2*4^n-1 end.
Definition capacity ka i N q :=
 let P:=PL ka (S i) in let l:=lamT i in let k:=kapT ka i in
 let M:=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z in
 ((l^Z.of_nat N*vL l k (M+1)-1)/(muL l^Z.of_nat N*l^Z.of_nat (q-1)))%Z.
Fixpoint ceiling ka A b i n {struct n} : Z :=
 let N:=marks A b i n in let C:=capacity ka i (N+2*4^n) (4^S n) in
 match n with
 | 0=>C
 | S h=>Z.min C (pull (PL ka (S i)) (lamT i) N (ceiling ka A b (S i) h))
 end.
Lemma next_mode A b i : older (row_mode A b i)=row_mode A b (S i).
Proof. destruct i as [|[|i]];reflexivity. Qed.
Lemma next_row_date A b i n :
 upperTime (row_mode A b i) (row_date b i (S n))=row_date b (S i) n.
Proof.
 unfold upperTime,row_date. rewrite (Nat.pow_succ_r' 4 (S n)).
 destruct i as [|[|i]];cbn [row_mode omitted].
 - replace (16*b+4*4^S n) with ((4*b+4^S n)*4) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (4*b+4*4^S n) with ((b+4^S n)*4) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (0+4*4^S n) with ((0+4^S n)*4) by lia.
   rewrite Nat.div_mul by lia. lia.
Qed.
Lemma markers_exact A b i n :
 let mode:=row_mode A b i in let Q:=row_date b i n in
 countAt mode Q=marks A b i n /\
 countAt mode (Q+(4^S n-1))=marks A b i n+2*4^n.
Proof.
 cbv zeta. unfold row_date,marks. rewrite (Nat.pow_succ_r' 4 n).
 pose proof (Nat.pow_nonzero 4 n ltac:(lia)).
 destruct i as [|[|i]];cbn [row_mode countAt];try unfold markerAt.
 - split.
   + replace (16*b+4*4^n+1) with (1+(8*b+2*4^n)*2) by lia.
     rewrite Nat.div_add by lia. change (1/2) with 0. lia.
   + replace (16*b+4*4^n+(4*4^n-1)+1) with ((8*b+4*4^n)*2) by lia.
     rewrite Nat.div_mul by lia. lia.
 - split.
   + replace (4*b+4*4^n+1) with (1+(2*b+2*4^n)*2) by lia.
     rewrite Nat.div_add by lia. change (1/2) with 0. lia.
   + replace (4*b+4*4^n+(4*4^n-1)+1) with ((2*b+4*4^n)*2) by lia.
     rewrite Nat.div_mul by lia. lia.
 - split.
   + replace (0+4*4^n-1) with (1+(2*4^n-1)*2) by lia.
     rewrite Nat.div_add by lia. reflexivity.
   + replace (0+4*4^n+(4*4^n-1)-1) with ((2*4^n-1+2*4^n)*2) by lia.
     rewrite Nat.div_mul by lia. reflexivity.
Qed.
End lin3e303_number.

Module lin3e303_exact.
Import lin3e41_tow lin3e38_lvl lin3e263_age lin3e39_inst lin3e283_age lin3e287_level lin3e302_limit lin3e303_bound lin3e303_number.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition numeric_row ka i d :=
 dP d=PL ka (S i) /\ dlam d=lamT i /\ dkap d=kapT ka i /\
 dM d=((4^Z.of_nat (dP d)-(12*Z.of_nat (dP d)+16))/4)%Z.
Lemma numeric_table ka v x u y a j w i :
 numeric_row ka i (table_at ka v x u y a j w i).
Proof. destruct i as [|[|[|[|i]]]];repeat split;reflexivity. Qed.
Local Opaque dlam dP dkap dM lin3e27_geo.vL pull lamT kapT PL.
Lemma numeric_limit ka A b i n d :
 numeric_row ka i d ->
 limit d (row_mode A b i) (row_date b i n) (4^S n)=
 capacity ka i (marks A b i n+2*4^n) (4^S n).
Proof.
 intros (P & L & K & M). unfold limit,capacity.
 rewrite (proj2 (markers_exact A b i n)),M,P,L,K. reflexivity.
Qed.
Local Opaque limit capacity marks.
Theorem numeric_bound n ka A b i (D:nat->ldat) :
 (forall j,numeric_row ka (i+j) (D j)) ->
 tower_bound n D (Stamp (row_mode A b i) n 1) (row_date b i n)=ceiling ka A b i n.
Proof.
 revert i D. induction n as [|n IH];intros i D G.
 - specialize (G 0). rewrite Nat.add_0_r in G. exact (numeric_limit _ _ _ _ _ _ G).
 - pose proof (G 0) as R. rewrite Nat.add_0_r in R.
   cbn [tower_bound ceiling source]. rewrite (numeric_limit _ _ _ _ _ _ R),age_lower,
     next_row_date,(proj1 (markers_exact A b i (S n))),(proj1 R),(proj1 (proj2 R)).
   change (over (Stamp (row_mode A b i) (S n) 1)) with (Stamp (older (row_mode A b i)) n 1).
   rewrite next_mode. rewrite IH;[reflexivity|].
   intro j. replace (S i+j) with (i+S j) by lia. exact (G (S j)).
Qed.
End lin3e303_exact.

Module lin3e304_drift.
Import lin3e302_test lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition drift l C V N t :=
 muL l^Z.of_nat N * lamNext l^Z.of_nat t * V < l^Z.of_nat (S N) * C.
Lemma four_turns l C V N t :
 2<=l -> (0<t)%nat ->
 (fits_weight l C V (N+2*t) (4*t-1) <-> drift l C V N t).
Proof.
 intros L P. unfold fits_weight,drift,lamNext.
 assert (H:0<l^Z.of_nat (2*t-1)) by (apply Z.pow_pos_nonneg;lia).
 assert (X:l^Z.of_nat (4*t-1)=l^Z.of_nat (2*t-1)*l^Z.of_nat (2*t)).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (Y:l^Z.of_nat (N+2*t)=l^Z.of_nat (2*t-1)*l^Z.of_nat (S N)).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite X,Y,Nat2Z.inj_add,Z.pow_add_r by lia.
 rewrite <-Z.pow_mul_r by lia. rewrite Z.pow_mul_l by lia.
 replace (2*Z.of_nat t) with (Z.of_nat (2*t)) by lia.
 symmetry. transitivity (l^Z.of_nat (2*t-1)*(muL l^Z.of_nat N*(l^Z.of_nat (2*t)*muL l^Z.of_nat (2*t))*V) < l^Z.of_nat (2*t-1)*(l^Z.of_nat (S N)*C)).
 - apply Z.mul_lt_mono_pos_l. exact H.
 - match goal with |- (?a < ?b <-> ?c < ?d) =>
   replace a with c by ring; replace b with d by ring end. reflexivity.
Qed.
End lin3e304_drift.

Module lin3e304_many.
Import lin3e41_tow lin3e38_lvl lin3e259_index lin3e263_age lin3e39_inst lin3e290_peak lin3e302_test lin3e27_geo lin3e303_number lin3e303_exact
 lin3e304_drift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition threshold ka i :=
 let P:=PL ka (S i) in
 let M:=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z in
 vL (lamT i) (kapT ka i) (M+1).
Definition row_check ka A b i n J V :=
 drift (lamT i) (threshold ka i) V (marks A b i n) (J*4^n).
Lemma more_markers A b i n t :
 0<t ->
 countAt (row_mode A b i) (row_date b i n+(4*t-1))=marks A b i n+2*t.
Proof.
 intro H. unfold row_date,marks. rewrite (Nat.pow_succ_r' 4 n).
 pose proof (Nat.pow_nonzero 4 n ltac:(lia)).
 destruct i as [|[|i]];cbn [row_mode countAt];try unfold markerAt.
 - replace (16*b+4*4^n+(4*t-1)+1) with ((8*b+2*4^n+2*t)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (4*b+4*4^n+(4*t-1)+1) with ((2*b+2*4^n+2*t)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (0+4*4^n+(4*t-1)-1) with ((2*4^n-1+2*t)*2) by lia.
   rewrite Nat.div_mul by lia. reflexivity.
Qed.
Local Opaque dlam dP dM dkap lamT kapT PL vL drift.
Theorem many_turns ka A b i n J d r :
 0<J -> LvD d -> numeric_row ka i d ->
 (fits_at d (row_mode A b i) (row_date b i n) r (J*4^S n) <->
   row_check ka A b i n J (vL (dlam d) (dkap d) r)).
Proof.
 intros H D (P & L & K & M).
 assert (T:0<J*4^n) by (apply Nat.mul_pos_pos;[exact H|pose proof (Nat.pow_nonzero 4 n ltac:(lia));lia]).
 rewrite weight_criterion by exact D. unfold weight_ok,row_check,threshold.
 replace (J*4^S n) with (4*(J*4^n)) by (rewrite Nat.pow_succ_r';ring).
 rewrite more_markers by assumption.
 rewrite four_turns by (try exact (proj1 (proj2 D));lia).
 rewrite M,P,L,K. split;[intro B;apply B;lia|auto].
Qed.
End lin3e304_many.

Module lin3e502_tower.
Import Individual62 lin3e36_res lin3e36_resK lin3e484_both lin3e221_blocks lin3e494_front.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stripe_blocks ka i t nn : 3<=ka -> i0K ka<=i ->
 fitsK ka nn -> i-i0K ka+2<=nn -> stripe ka i t=blocks ka i t.
Proof.
 intros K I F J. pose proof (aligned_amount ka (i-i0K ka) nn K F J) as X.
 replace (i0K ka+(i-i0K ka)) with i in X by lia.
 unfold stripe,blocks,values,each. rewrite X. cbn [List.map]. rewrite map_map. reflexivity.
Qed.
End lin3e502_tower.

Module lin3e508_gate.
Import lin3e35_kap lin3e508_land lin3e492_quick lin3e502_date lin3e506_merge lin3e506_follow lin3e506_cycle lin3e506_move lin3e506_pre lin3e506_prefix.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem uniform_trail ka i t :
 20<=ka -> 2*(2+t)+8<=i<=12*ka -> 3*(2+t)<=i -> lowerTrail ka i t.
Proof. intros K L U j J. apply uniform_lower;lia. Qed.
Definition mergeChecks ka Q :=
 let i:=36+8*Q in let j:=9+2*Q in
 lowerMerge ka (i+2) (S j) /\ lowerMerge ka (i+6) (S (S j)).
Definition childCheck ka Q :=
 exists d, 2*S (ka+d)<=P0K ka /\ next_test_at ka (36+8*Q) (9+2*Q) d=true.
Lemma gate_iff ka Q :
 20<=ka -> Q<first_date ka ->
 (lowGate ka Q <-> mergeChecks ka Q /\ childCheck ka Q).
Proof.
 intros K B. unfold first_date in B.
 assert (D:8*Q<ka-12) by (apply Nat.mul_lt_mono_pos_l with (p:=8) in B;[pose proof (Nat.mul_div_le (ka-12) 8 ltac:(lia));lia|lia]).
 unfold lowGate,stripeGate,lowerCycle,lowerPair,mergeChecks,childCheck. cbv zeta.
 replace (20+8*Q+8+8) with (36+8*Q) by lia.
 replace (2+S (S (S (S (3+2*Q))))) with (9+2*Q) by lia.
 split.
 - intros (_ & ((_ & X) & _ & _ & Y) & H). exact (conj (conj X Y) H).
 - intros [[X Y] H]. split;[apply uniform_trail;lia|]. split;[|exact H].
   split;[split;[apply uniform_trail;lia|exact X]|].
   split;[apply uniform_trail;lia|]. split;[apply uniform_trail;lia|exact Y].
Qed.
Theorem lower_iff_checks ka :
 20<=ka ->
 (lowerChecks ka <-> forall Q, Q<first_date ka -> mergeChecks ka Q /\ childCheck ka Q).
Proof.
 intro K. unfold lowerChecks. split;intros A Q D;apply (gate_iff ka Q K D);apply A;exact D.
Qed.
End lin3e508_gate.

Module lin3e509_open.
Import lin3e502_date lin3e506_prefix lin3e508_gate lin3e509_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Theorem paid_merges ka Q :
 20<=ka -> Q<first_date ka -> mergeChecks ka Q.
Proof.
 intros K Q0. unfold first_date in Q0.
 assert (B:8*Q<ka-12) by (apply Nat.mul_lt_mono_pos_l with (p:=8) in Q0;[pose proof (Nat.mul_div_le (ka-12) 8 ltac:(lia));lia|lia]).
 unfold mergeChecks. cbv zeta. split;apply uniform_merge;lia.
Qed.
Definition children ka := forall Q, Q<first_date ka -> childCheck ka Q.
Theorem lower_children ka : 20<=ka -> (lowerChecks ka <-> children ka).
Proof.
 intro H. rewrite (lower_iff_checks ka H). split.
 - intros L Q D. exact (proj2 (L Q D)).
 - intros L Q D. exact (conj (paid_merges ka Q H D) (L Q D)).
Qed.
End lin3e509_open.

Module lin3e510_bridge.
Import lin3e35_kap lin3e508_dist lin3e508_size lin3e83_law lin3e92_crossz lin3e481_width lin3e488_link lin3e488_res lin3e492_cycle lin3e492_quick
 lin3e510_size lin3e510_cert lin3e93_sweep.
Local Open Scope Z_scope.
Lemma cycle_small ka i j m y :
 (2<=j)%nat -> (i=m+2*j)%nat ->
 15*Z.of_N y=smallA m j+p4 ka*smallB m j ->
 8*Z.of_N y<p4 (ka+widthR m) ->
 cycle_res ka i j (ka+widthR m)=Z.of_N y.
Proof.
 intros J I E U. unfold cycle_res.
 assert (V:15*Z.of_N y=1600*p4 ka+275+1021*1025*Yq ka i j+p4 (ka+widthR m)*0).
 { rewrite (splitY ka i m j J I),E. unfold smallA,smallB. ring. }
 rewrite <-(lin3e488_res.residue15 _ _ _ _ V). apply Z.mod_small;lia.
Qed.
Local Open Scope nat_scope.
Lemma child_space ka m : 18<=m<=ka ->
 2*(ka+widthR m)<=P0K ka /\ 2*(ka+4)+(ka+widthR m-1)+2<=child_size ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold child_size,PK,widthR,pK in *. lia.
Qed.
Theorem child_all ka i j m :
 18<=m<=ka -> 2<=j<=m -> i=m+2*j ->
 let d:=widthR m-1 in
 2*S (ka+d)<=P0K ka /\ next_test_at ka i j d=true.
Proof.
 intros K J I d.
 set (h:=ka+widthR m-1).
 assert (A:ka+d=h) by (unfold d,h,widthR;lia).
 assert (B:S h=ka+widthR m) by (unfold h,widthR;lia).
 destruct (child_space ka m K) as [C D]. fold h in D.
 split;[rewrite A,B;exact C|].
 destruct (amount_child ka m j ltac:(lia) J) as (y & E & L & U).
 pose proof (cycle_small ka i j m y (proj1 J) I E U) as Y.
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,B. exact U. }
 destruct (lin3e514_wide.wide_words ka m j y ltac:(clear - K;lia) J E M) as (R & F & G).
 assert (P:(4*N.of_nat (child_size ka)+7<=y)%N).
 { unfold childN in L. rewrite (compact_size ka ltac:(clear - K;lia)).
   pose proof (quad_pos ka). clear - L H. lia. }
 unfold next_test_at. rewrite A,B,Y,N2Z.id,<-compact_size by (clear - K;lia).
 apply by_prices;try assumption.
 - unfold h,widthR. clear - K. lia.
 - unfold h,widthR. clear - K. lia.
 - clear - D. lia.
 - apply (proj2 (min_width ka (ka+4) ltac:(clear - K;lia))). lia.
Qed.
End lin3e510_bridge.

Module lin3e510_open.
Import lin3e502_date lin3e506_prefix lin3e508_gate lin3e509_open lin3e510_bridge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Theorem all_children ka : 20<=ka -> children ka.
Proof.
 intros K Q B. unfold first_date in B.
 assert (D:8*S Q<=ka-12) by (pose proof (Nat.Div0.mul_div_le (ka-12) 8);lia).
 unfold childCheck. exists (lin3e510_size.widthR (18+4*Q)-1).
 exact (child_all ka (36+8*Q) (9+2*Q) (18+4*Q) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Theorem all_lower ka : 20<=ka -> lowerChecks ka.
Proof. intro K. exact (proj2 (lower_children ka K) (all_children ka K)). Qed.
End lin3e510_open.

Module lin3e525_bridge.
Import lin3r_rules lin3e20_zone lin3e223_place lin3e502_date lin3e227_relay lin3e504_shape lin3e369_relay lin3e368_origin lin3e221_loop lin3e137_cnt
 lin3e96_ind lin3e505_clock lin3e502_tower lin3e221_blocks lin3e223_eight lin3e224_rear lin3e360_open lin3e510_open lin3e494_front lin3e525_tick
 lin3e525_young lin3e500_amount lin3e223_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due
 lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD balanceAt.
Notation mature := lin3h05_origin.mature.
Notation freeAt := lin3h05_origin.freeAt.
Lemma mature_at n Fb Q r c :
 let ka:=level n in 20<=ka -> first_date ka<=Q -> 2*Q<=ka+2 ->
 young n Fb (20+8*Q) (3+2*Q) r c ->
 (exists s m, carryData ka (20+8*Q) (3+2*Q) s m) ->
 mature n Fb Q r c.
Proof.
 intros ka K D H (A & u & x & C & V & P) (s & m & E).
 destruct (date_gates n Q K H D) as (I & L & S0' & G & G1).
 pose proof (lin3e505_clock.lower_room n Q K D H) as F.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (b:=i+8) in *.
 assert (T:stripe ka (b+6) (S (S (S (S t))))=blocks ka (b+6) (S (S (S (S t))))).
 { unfold relayIndex in S0'. fold ka in I,F. eapply stripe_blocks;[lia|unfold b;lia|exact F|].
   unfold b,pairBase. lia. }
 assert (X:from_index (S n) Fb (i+16)=
    restAt ka false (cntA (S n) false) (18+4*Q) (Lres (S n) Fb)).
 { unfold from_index,restAt. replace (i+16) with (firstIndex false (18+4*Q)) by exact (eq_sym S0').
   unfold firstIndex,lin3e368_origin.origin. rewrite Nat.add_0_r. reflexivity. }
 assert (Y:saved_gap ka i t=newGap ka b (S (S t)) s m).
 { unfold saved_gap,newGap,upperReturn. rewrite (saved_exact ka i t s m ltac:(lia)
     ltac:(unfold i,t;lia) E). reflexivity. }
 fold ka in P. rewrite T,X,Y in P.
 refine (conj I (conj L (conj S0' (conj G (conj G1 _))))).
 exists s,m,u,x. exact (conj E (conj C P)).
Qed.
Theorem before_class n Fb R Q z z' c :
 let ka:=level n in Q<first_date ka ->
 freeAt n Fb R Q z c -> Rise (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka D H T. unfold freeAt in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_lt _ _) D) in H.
 pose proof (Nat.Div0.mul_div_le (ka-12) 8) as V. change (8*first_date ka<=ka-12) in V.
 assert (K:20<=ka) by lia.
 assert (N:20+8*Q+8+16<=cntA (S n) false).
 { pose proof (kL_ge (S n)). unfold cntA. unfold ka,level in *. destruct (Nat.even (S n));lia. }
 destruct (young_move n Fb c (20+8*Q) (3+2*Q) z z' R ltac:(fold ka;lia) ltac:(lia)
    ltac:(fold ka;lia) N (all_lower ka K Q D) H
    (fun X=>ltac:(pose proof (rise_sound _ _ _ _ T (Z.of_N X)) as W;rewrite N2Z.id in W;exact W)))
    as (dst & P & A & B).
 exists dst. split;[exact P|].
 replace (20+8*S Q) with (20+8*Q+8) by lia.
 replace (3+2*S Q) with (S (S (3+2*Q))) by lia.
 destruct (S Q <? first_date ka) eqn:J;[exact A|]. apply Nat.ltb_ge in J.
 apply mature_at;[exact K|exact J|fold ka;lia| |].
 all: replace (20+8*S Q) with (20+8*Q+8) by lia;
      replace (3+2*S Q) with (S (S (3+2*Q))) by lia;assumption.
Qed.
End lin3e525_bridge.

Module lin3e525_relay.
Import lin3r_rules lin3e223_place lin3e502_date lin3e227_relay lin3e369_depth lin3e369_relay lin3e223_cycle lin3e221_loop lin3e137_cnt lin3e525_tick
 lin3e224_class lin3e525_bridge lin3e224_margin lin3e228_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due
 lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD balanceAt.
Definition roomAt n Q :=
 2*(18+4*S Q)<=cntA (S n) false /\
 margin (level n) (20+8*Q+8*2) (3+2*Q+2*2).
Lemma current_range ka Q : first_date ka<=Q ->
 largeExp ka (20+8*Q) (3+2*Q).
Proof. rewrite correct_date. unfold largeExp. lia. Qed.
Theorem free_step n Fb R Q z z' c :
 let ka:=level n in roomAt n Q ->
 freeAt n Fb R Q z c ->
 Rise (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka [J M] H T.
 destruct (lt_dec Q (first_date ka)) as [D|D];[exact (before_class _ _ _ _ _ _ _ D H T)|].
 assert (D0:first_date ka<=Q) by lia.
 unfold freeAt in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_ge _ _) D0) in H.
 rewrite (proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
 unfold mature in *.
 assert (W:window ka (20+8*Q) (3+2*Q) 2)
   by exact (conj (current_range ka Q D0) (conj (le_n _) M)).
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W 2 (le_n _)) as [A _].
 pose proof (window_both _ _ _ _ _ _ (proj1 H) (proj1 (proj2 (proj2 H))) W) as F.
 assert (U:upperStep ka (20+8*Q) (3+2*Q) z z').
 { intros x y _. pose proof (rise_sound _ _ _ _ T (Z.of_N (bigToken x y))) as L.
   rewrite N2Z.id in L. exact L. }
 replace (18+4*S Q) with (fourMore (18+4*Q)) in J |- * by (unfold fourMore;lia).
 replace (20+8*S Q) with (nextEight (20+8*Q)) by (unfold nextEight;lia).
 replace (3+2*S Q) with (twoExtra (3+2*Q)) by (unfold twoExtra;lia).
 replace (20+8*Q+8*2) with (nextEight (nextEight (20+8*Q))) in A by (unfold nextEight;lia).
 replace (3+2*Q+2*2) with (twoExtra (twoExtra (3+2*Q))) in A by (unfold twoExtra;lia).
 destruct (relay_both n false _ _ _ _ _ _ _ R c J F (le_n _) A U H)
     as (mid & dst & w & _ & B & C & X).
 exists dst. exact (conj (progress_trans _ _ _ _ B C) X).
Qed.
End lin3e525_relay.

Module lin3e526_path.
Import lin3e502_date lin3e221_loop lin3e137_cnt lin3e96_ind lin3e221_blocks lin3e223_eight lin3e360_open lin3e230_enter lin3e494_front lin3e500_amount
 lin3e525_bridge lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e223_place lin3e227_relay lin3e368_origin lin3e224_rear
 lin3e222_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3h15_e504_hist.due lin3e257_gate.outR lin3e257_div.token lin3e257_div.bill KR lin3e230_cost.thirdGap lin3e229_hit.hitValue lin3e237_value.price3
 balanceAt btoks afterChild.
Definition freeLeft n Fb Q :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 if Q <? first_date ka then ls (from_index (S n) Fb (i+16)) (btoks (stripe ka b a))
 else ls (restAt ka false (cntA (S n) false) (18+4*Q) (Lres (S n) Fb)) (btoks (blocks ka b a)).
Lemma free_up n Fb R Q z c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 freeAt n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y (denZ (upperP ka) z R).
Proof.
 intros ka i t. unfold freeAt,freeLeft. fold ka i t.
 destruct (Q <? first_date ka).
 - intros (_ & u & x & C & V & ->).
   exists u,x,(N.of_nat (afterChild ka (lin3e500_amount.saved_gap ka i t))).
   pose proof (proj1 C) as T. rewrite upperSize in T,V.
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in V. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
 - intros (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
   assert (K:3<=ka) by (unfold ka,level;lia).
   pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
   pose proof (proj1 C) as T. rewrite upperSize in D,T.
   exists u,x,(N.of_nat (afterChild ka (newGap ka (nextEight i) (twoExtra t) s m))).
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in D. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
End lin3e526_path.

Module lin3e514_gate.
Import lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e481_width lin3e488_link lin3e492_quick lin3e510_cert lin3e510_bridge lin3e514_wide
 lin3e510_size.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma room_twice ka m : 18<=ka /\ 18<=m<=2*ka ->
 2*(ka+widthR m)<=P0K ka /\ 2*(ka+4)+(ka+widthR m-1)+2<=child_size ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold child_size,PK,widthR,pK in *. lia.
Qed.
Theorem larger_child ka i j m :
 18<=ka /\ 18<=m<=2*ka -> 2<=j<=m -> i=m+2*j ->
 let d:=widthR m-1 in
 2*S (ka+d)<=P0K ka /\ next_test_at ka i j d=true.
Proof.
 intros K J I d.
 set (h:=ka+widthR m-1).
 assert (A:ka+d=h) by (unfold d,h,widthR;lia).
 assert (B:S h=ka+widthR m) by (unfold h,widthR;lia).
 destruct (room_twice ka m K) as [C D]. fold h in D.
 split;[rewrite A,B;exact C|].
 destruct (amount_child ka m j ltac:(lia) J) as (y & E & L & U).
 pose proof (cycle_small ka i j m y (proj1 J) I E U) as Y.
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,B. exact U. }
 destruct (wide_words ka m j y K J E M) as (R & F & G).
 assert (P:(4*N.of_nat (child_size ka)+7<=y)%N).
 { unfold lin3e510_size.childN in L. rewrite (compact_size ka ltac:(clear - K;lia)).
   pose proof (quad_pos ka). clear - L H. lia. }
 unfold next_test_at. rewrite A,B,Y,N2Z.id,<-compact_size by (clear - K;lia).
 apply by_prices;try assumption.
 - unfold h,widthR. clear - K. lia.
 - unfold h,widthR. clear - K. lia.
 - clear - D. lia.
 - apply (proj2 (min_width ka (ka+4) ltac:(clear - K;lia))). lia.
Qed.
End lin3e514_gate.

Module lin3e527_guard.
Import lin3e221_loop lin3e506_move lin3e506_cycle lin3e510_size lin3e514_gate lin3e508_gate lin3e509_merge lin3e137_cnt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e229_hit.hitValue lin3e237_value.price3 lin3e9_inv.btoks lin3e222_child.afterChild
 lin3e230_cost.thirdGap lin3e203_ret.power lin3e257_exit.exitR lin3e227_relay.balanceAt lin3h15_e504_hist.due.
Definition resetRoom ka Q := 20<=ka /\ 18+4*Q<=2*ka.
Lemma reset_gate n Q :
 let ka:=level n in let b:=20+8*Q+8 in
 resetRoom ka Q ->
 b+14<=12*ka /\ b+16<=cntA (S n) false /\
 stripeGate ka b (S (S (3+2*Q))).
Proof.
 intros ka b [K D]. unfold b. split;[lia|]. split.
 - pose proof (kL_ge (S n)). unfold cntA. unfold ka,level in *. destruct (Nat.even (S n));lia.
 - fold ka. unfold stripeGate,lowerCycle,lowerPair. cbv zeta.
   split;[apply uniform_trail;lia|]. split.
   + split;[split;[apply uniform_trail|apply uniform_merge];lia|].
     split;[apply uniform_trail;lia|]. split;[apply uniform_trail|apply uniform_merge];lia.
   + exists (widthR (18+4*Q)-1). apply (larger_child _ _ _ (18+4*Q));lia.
Qed.
End lin3e527_guard.

Module lin3e526_left.
Import lin3e502_date lin3e504_shape lin3e221_loop lin3e502_tower lin3e221_blocks lin3e360_open lin3e494_front lin3e505_clock lin3e9_inv
 lin3e368_origin lin3e526_path lin3r_round.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e257_gate.outR lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e229_hit.hitValue lin3e237_value.price3 lin3e227_relay.balanceAt btoks
 lin3e222_child.afterChild lin3h15_e504_hist.due lin3e230_cost.thirdGap lin3e203_ret.power.
Lemma stripe_left n Fb Q :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 20<=ka -> 2*Q<=ka+2 ->
 freeLeft n Fb Q =
 ls (from_index (S n) Fb (i+16)) (btoks (stripe ka (i+8+6) (S (S (S (S t)))))).
Proof.
 intros ka i t K H. unfold freeLeft. fold ka i t.
 destruct (Q <? first_date ka) eqn:D;[reflexivity|]. apply Nat.ltb_ge in D.
 destruct (date_gates n Q K H D) as (I & L & S0' & G & G1).
 pose proof (lin3e505_clock.lower_room n Q K D H) as F.
 fold i t ka in S0',F,I.
 assert (T:stripe ka (i+8+6) (S (S (S (S t))))=blocks ka (i+8+6) (S (S (S (S t))))).
 { unfold relayIndex in S0'. eapply stripe_blocks;[lia|lia|exact F|].
   unfold pairBase. lia. }
 rewrite T. unfold from_index,restAt.
 replace (i+16) with (firstIndex false (18+4*Q)) by exact (eq_sym S0').
 unfold firstIndex,lin3e368_origin.origin. rewrite Nat.add_0_r. reflexivity.
Qed.
End lin3e526_left.

Module lin3e525_depth.
Import lin3r_rules lin3e223_place lin3e227_relay lin3e221_loop lin3e525_tick lin3e255_depth lin3e221_next lin3e525_bridge lin3e224_margin
 lin3e525_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due
 lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD balanceAt.
Notation bills := (@lin3h15_e525_depth.bills false).
Definition FreeBlock q :=
 forall n Fb R Q z z' c,
 roomAt n (Q+q-1) -> bills (level n) Q q z z' -> freeAt n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (Q+q) z' dst.
Lemma earlier_room n Q J : Q<=J -> roomAt n J -> roomAt n Q.
Proof. unfold roomAt,margin,smallIndex. lia. Qed.
Lemma bills_cut ka p q Q z z' :
 bills ka Q (p+q) z z' <->
 exists m, bills ka Q p z m /\ bills ka (Q+p) q m z'.
Proof.
 revert Q z. induction p as [|p IH];intros Q z.
 - rewrite Nat.add_0_r. cbn [bills Nat.add]. split;[intro H;exists z;auto|intros (m & -> & H);exact H].
 - replace (Q+S p) with (S Q+p) by lia. cbn [Nat.add bills].
   split.
   + intros (t & H & A). apply IH in A. destruct A as (m & B & C).
     exists m. split;[exists t;auto|exact C].
   + intros (m & (t & H & B) & C). exists t. split;[exact H|].
     apply IH. exists m;auto.
Qed.
Lemma block_one : FreeBlock 1.
Proof.
 intros n Fb R Q z z' c J (t & A & E) H. change (t=z') in E. subst t.
 replace (Q+1-1) with Q in J by lia. rewrite Nat.add_1_r.
 exact (free_step _ _ _ _ _ _ _ J H A).
Qed.
Theorem join_blocks p q : 1<=p -> 1<=q -> FreeBlock p -> FreeBlock q -> FreeBlock (p+q).
Proof.
 intros P Q0 A B n Fb R Q z z' c J U H.
 destruct (proj1 (bills_cut _ p q _ _ _) U) as (m & X & Y).
 destruct (A n Fb R Q _ _ c (earlier_room n (Q+p-1) (Q+(p+q)-1) ltac:(lia) J) X H) as (mid & V & M).
 rewrite Nat.add_assoc in J |- *.
 destruct (B n Fb R (Q+p) _ _ mid J Y M) as (dst & W & D).
 exists dst. exact (conj (progress_trans _ _ _ _ V W) D).
Qed.
Definition FreeDepthInv d := FreeBlock (turns d).
Theorem free_successor d : 3<=d -> FreeDepthInv d -> FreeDepthInv (S d).
Proof.
 intros D IH. unfold FreeDepthInv. rewrite double_turns by exact D.
 assert (P:1<=turns d) by (unfold turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia).
 exact (join_blocks _ _ P P IH IH).
Qed.
End lin3e525_depth.

Module lin3e526_join.
Import lin3e41_tow lin3e221_loop lin3e255_depth lin3e525_bridge lin3e525_relay lin3e525_depth lin3e277_rows lin3r_rules lin3e223_place lin3e227_relay
 lin3e526_stop lin3e224_rear lin3e526_path.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3h15_e504_hist.due lin3e257_gate.outR lin3e257_div.token
 lin3e257_div.bill lin3e9_unit.KR lin3e230_cost.thirdGap lin3e229_hit.hitValue lin3e237_value.price3 balanceAt lin3e9_inv.btoks
 lin3e222_child.afterChild.
Definition atShort n Fb R Q ds ss dst :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 exists u x, carryData ka (i+8) (S (S t)) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (freeLeft n Fb Q) R dst.
Theorem free_stop n Fb R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 stops d ds row t (balanceAt ka (20+8*Q) (3+2*Q)) ->
 freeAt n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShort n Fb R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (free_up _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (stops_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeft n Fb Q) R) as (dst & P & D).
 exists dst. split;[exact P|exists u,x;auto].
Qed.
Definition ShortBlock p :=
 forall n Fb R Q q z d ds row t c,
 let ka:=level n in let J:=Q+q in
 q<p ->
 (0<q -> roomAt n (J-1)) ->
 bills ka Q q z (zoneT (d::ds) (row::t) []) ->
 dP d=upperP ka ->
 stops d ds row t (balanceAt ka (20+8*J) (3+2*J)) ->
 freeAt n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ atShort n Fb R J (d::ds) (row::t) dst.
Theorem short_successor p :
 0<p -> FreeBlock p -> ShortBlock p -> ShortBlock (p+p).
Proof.
 intros P F IH n Fb R Q q z d ds row t c ka J I M U E V H.
 destruct (lt_dec q p) as [L|L].
 - exact (IH _ _ _ _ _ _ _ _ _ _ _ L M U E V H).
 - replace q with (p+(q-p)) in U by lia.
   destruct (proj1 (bills_cut _ _ _ _ _ _) U) as (w & A & B).
   destruct (F n Fb R Q _ w c (earlier_room n (Q+p-1) (J-1) ltac:(unfold J;lia) (M ltac:(lia))) A H)
     as (mid & X & Y).
   replace J with (Q+p+(q-p)) in M,V |- * by (unfold J;lia).
   destruct (IH n Fb R (Q+p) (q-p) w d ds row t mid ltac:(lia)
      (fun _=>M ltac:(lia)) B E V Y) as (dst & T & D).
   exists dst. exact (conj (progress_trans _ _ _ _ X T) D).
Qed.
Definition DepthWithShort depth := FreeDepthInv depth /\ ShortBlock (turns depth).
Theorem depth_with_short depth : 3<=depth -> DepthWithShort depth.
Proof.
 intro D. induction D as [|depth D IH].
 - split;[exact block_one|].
   intros n Fb R Q q z d ds row t c ka J I M U E V H.
   change (q<1) in I. assert (q=0) by lia. subst q. unfold J in *.
   rewrite Nat.add_0_r in *. cbn [bills] in U. subst z.
   exact (free_stop _ _ _ _ _ _ _ _ _ E V H).
 - destruct IH as [F S0]. split;[exact (free_successor _ D F)|].
   rewrite double_turns by exact D. apply short_successor;[|exact F|exact S0].
   unfold turns. pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia.
Qed.
End lin3e526_join.

Module lin3e391_range.
Import lin3e9_unit lin3e38_sz lin3e39_sz lin3e41_tow lin3e42_fast lin3e257_budget lin3e257_peak lin3e257_forget lin3e257_jump lin3e289_part
 lin3e288_class lin3e230_cost lin3e230_tight lin3e232_upper lin3e34_tr lin3e227_upper lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lower_at P y a b :
 RegA P -> 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y ->
 0<=a -> 4*b<=4^Z.of_nat P ->
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros H E A D.
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
End lin3e391_range.
