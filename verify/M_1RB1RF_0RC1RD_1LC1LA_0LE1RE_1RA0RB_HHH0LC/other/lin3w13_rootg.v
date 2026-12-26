From L3 Require lin3f68_mark lin3h78_wide lin3i45_band.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e659_bound lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e305_room lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product lin3e550_scale lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e548_cut.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3i04_start lin3i20_start lin3e550_scale lin3e547_product lin3e309_factors lin3e305_room lin3e504_band lin3e92_inv lin3e38_fin.
Local Open Scope Z_scope.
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
Lemma due_nn k : (7<=k)%nat -> 0<=due k 0%nat.
Proof. intro K. pose proof (proj1 (due_band k 0 ltac:(lia) ltac:(lia))). unfold lo2K in *. lia. Qed.
Lemma kap_nn k : (7<=k)%nat -> 0<=kap2K k.
Proof. intro K. exact (kap_all k 0 ltac:(lia)). Qed.
Lemma reg_row k : (7<=k)%nat -> RegSz (upperP k).
Proof. intro K. exact (regPL k 1 ltac:(lia)). Qed.
Lemma yq_pos k : (7<=k)%nat -> 0<Yq k 20 5.
Proof. intro K. apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia|lia]. Qed.
Local Opaque startMass limitMass root_power base_power kap2K pK AP N1 N2 cL20 M2K due upperP vL capital lowD.
Lemma first_gain : increase 1=273269653501. Proof. vm_compute. reflexivity. Qed.
Lemma kap_tiny k : (7<=k)%nat -> 273269653501*kap2K k<=limitMass k.
Proof.
 intro K. pose proof (proj1 (full_limit k 1) (safe_small k 1 ltac:(lia) ltac:(lia))) as X.
 rewrite first_gain in X.
 rewrite start_form in X. pose proof (due_nn k K). pose proof (kap_nn k K). lia.
Qed.
Lemma limit_high k : (7<=k)%nat -> 4*limitMass k<=lam2*root_power k.
Proof.
 intro K. pose proof (kap_tiny k K) as A. rewrite limit_form in A |- *.
 pose proof (kap_nn k K) as B.
 assert (M:4*M2K k<=root_power k).
 { rewrite m2_form,rp_form.
   pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)). lia. }
 unfold lam2. lia.
Qed.
Lemma limit_low k : (7<=k)%nat -> 30*limitMass k<=vL lam2 (kap2K k) (AP (upperP k)).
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
Theorem under_mass k G : (7<=k)%nat -> 64<=pK k -> 0<=G -> (G+29)*Yq k 20 5*N1<=30*(N2*base_power k) ->
 G*startMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intros K P N H. pose proof (Z.div_mod (G+29) 30 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (G+29) 30 ltac:(lia)) as M.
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
Theorem under_ap k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (gainAt lam2 C m+29)*Yq k 20 5*N1<=30*(N2*base_power k) -> valueAt (lowD k 3) (due k 0%nat) C m<=AP (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (under_mass k _ K P G0 H) as M. rewrite cap_form in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E. rewrite <-E in M.
 clear - M. lia.
Qed.
Theorem over_limit k C : (7<=k)%nat -> 64<=pK k -> 0<=increase C ->
 lam2*2^30*base_power k<increase C*(cL20*4096*Yq k 20 5) -> ~rootLimit k C.
Proof.
 intros K P I0 H L. apply (proj1 (full_limit k C)) in L.
 destruct (sharp_start k ltac:(lia) P) as [S E]. pose proof (limit_high k K) as U. rewrite E in U.
 assert (B:0<base_power k) by (rewrite bp_form;apply Z.pow_pos_nonneg;lia).
 clear E. set (I:=increase C) in *. clearbody I. set (m:=startMass k) in *. clearbody m.
 set (y:=cL20*4096*Yq k 20 5) in *. clearbody y. set (x:=base_power k) in *. clearbody x. set (lim:=limitMass k) in *. clearbody lim.
 assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
 assert (U':4*lim*x<=lam2*2^32*x*x^15*x).
 { replace (lam2*2^32*x*x^15*x) with (lam2*(2^32*x^16)*x) by ring. apply Z.mul_le_mono_nonneg_r;[lia|exact U]. }
 apply (proj1 (Z.mul_lt_mono_pos_r (x^15*x) _ _ (Z.mul_pos_pos _ _ P15 B))) in H.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ I0 S) as S1.
 replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x ltac:(lia) L) as L1.
 replace (I*m*x) with (I*(m*x)) in L1 by ring.
 replace (lam2*2^32*x*x^15*x) with (4*(lam2*2^30*x*(x^15*x))) in U' by ring.
 lia.
Qed.
Theorem date_between k C : (7<=k)%nat -> rootLimit k C -> ~rootLimit k (S C) -> rootDate k=S C.
Proof.
 intros K A B. pose proof (at_cut k _ C ltac:(lia) (root_date k K)) as L. pose proof (at_cut k _ (S C) ltac:(lia) (root_date k K)) as H.
 pose proof (proj1 L A) as P. assert (J:~(S C<rootDate k)%nat) by (intro W;exact (B (proj2 H W))). lia.
Qed.
Lemma n1_val : N1=3590004782356843500355785734662321680034230697984. Proof. vm_compute. reflexivity. Qed.
Lemma n2_val : N2=307673983997509946572800000. Proof. vm_compute. reflexivity. Qed.
Lemma band_const x w y : 0<=y -> 1000<=x -> 28*(1021*256*1021*(y*(lam2*x)))<w -> (x+29)*y*N1<=30*(N2*w).
Proof.
 intros Y X A. rewrite n1_val,n2_val. unfold lam2 in *. pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y X) as E.
 replace (y*(68317413376*x)) with (68317413376*(y*x)) in A by ring. replace ((x+29)*y) with (y*x+29*y) by ring.
 revert A E Y. generalize (y*x). clear. intros. lia.
Qed.
Theorem zero_wide k : (7<=k)%nat -> 64<=pK k -> lin3i45_band.wideFour k (lastTurn k) ->
 (0<wideMarker (lowD k 3) (due k 0%nat) (S (lastTurn k)))%nat.
Proof.
 intros K P [W _]. cbv zeta in W. pose proof (proj1 (turn_spec k K)) as T. pose proof (room_past k _ K (root_date k K)) as Rm.
 apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|].
 destruct (bottom_ready k K) as [V R].
 rewrite dp_row. apply under_ap;[exact K|exact P|lia|].
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 unfold measured in W. replace (Z.of_nat (lastTurn k+2)) with (Z.succ (Z.of_nat (S (lastTurn k)))) in W by lia.
 rewrite Z.pow_succ_r in W by lia.
 pose proof (yq_pos k K) as Y.
 assert (X:1000<=lam2^Z.of_nat (S (lastTurn k))).
 { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (0<lam2^Z.of_nat (lastTurn k)) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   change lam2 with 68317413376 at 1. lia. }
 rewrite bp_form. apply band_const;[lia|exact X|exact W].
Qed.
