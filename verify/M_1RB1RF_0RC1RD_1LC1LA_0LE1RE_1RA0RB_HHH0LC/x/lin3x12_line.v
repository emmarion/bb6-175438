From L3 Require lin3e27_geo lin3e302_pure lin3e305_room lin3e309_factors lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e555_order lin3e566_weight lin3e573_order lin3e83_law lin3e9_unit lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3h78_wide lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll lin3i43_cut lin3w07_sharp lin3w08_lean lin3w08_pow lin3w11_mass lin3w11_rows lin3w11_tests.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e27_geo lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
From L3 Require Import lin3w11_mass lin3w11_rows lin3w11_tests lin3w08_pow.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation base_power := lin3e309_factors.base_power.
Unset Lia Cache.
Unset Nia Cache.
Lemma line_two k : (7<=k)%nat -> 16336*BL k=massR k 0.
Proof. intro K. exact (lin3w08_lean.regular_line k K). Qed.
Lemma line_three k : (7<=k)%nat -> 16336*TBL k=massR k 1.
Proof. intro K. exact (eq_sym (lin3h70_third.third_scaleL true k ltac:(lia))). Qed.
Lemma mass_step k i W V : 16336*W=massR k i -> V=factor (PL k (S (S i))) (lamT (S i))*(cfL (lamT (S i)) 4 1*W) -> 16336*V=massR k (S i).
Proof.
 intros H ->. cbn [massR]. unfold lin3e566_weight.childWeight. rewrite <-H,cf41. generalize (factor (PL k (S (S i))) (lamT (S i))) (muL (lamT (S i))) (lamT (S i)^3).
 clear. intros. ring.
Qed.
Lemma line_mass k j : (7<=k)%nat -> 16336*WG k j=massR k (S (S j)).
Proof.
 intro K. induction j as [|j IH].
 - apply (mass_step k 1 (TBL k) _ (line_three k K)).
   change (WG k 0) with (factor (PL k 3) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))). rewrite unit_three. reflexivity.
 - apply (mass_step k (S (S j)) (WG k j) _ IH).
   change (WG k (S j)) with (factor (dP (rowG k j)) (dlam (rowG k j))*(cfL (dlam (rowG k j)) 4 1*WG k j)).
   rewrite (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j),(row_size k j). reflexivity.
Qed.
Definition highL k j u i : Prop := 16336*16*(lamT (S j)*cR j*base_power k)<=gainAt (lamT (S j)) u i*KL k j.
Definition zeroL k j u : Prop := 4096*(lamT (S j)^Z.of_nat u*KU k j)<=4095*8*16336*topN k j.
Definition cornL k j (U1 K1:nat) : Prop :=
 2^39*(lamT (S j)^7*(gainAt (lamT (S (S j))) U1 K1*(muL (lamT (S j))*lamT (S j)^3*KU k j)))<=16336*(cR j*base_power k).
Theorem high_line k j u i W : (7<=k)%nat -> 16336*W=massR k j -> highL k j u i ->
 16*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=gainAt (lamT (S j)) u i*W.
Proof.
 intros K E H. pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B. rewrite <-E in B.
 pose proof (lin3w11_rows.gain_nn _ u i (lin3e40_w4.lamT_ge (S j))) as G. rewrite (size_unit k j). unfold highL in H.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
 revert A C. generalize (gainAt (lamT (S j)) u i). generalize (KL k j) (unitR k j) (lamT (S j)) (cR j) (base_power k). clear. intros kl u l c w g A C.
 replace (g*(kl*u)) with (g*kl*u) in A by ring. replace (g*(16336*W)) with (16336*(g*W)) in A by ring.
 replace (16336*16*(l*c*w)*u) with (16336*(16*(l*(c*u*w)))) in C by ring. lia.
Qed.
Theorem zero_line k j d r u W : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) ->
 vL (lamT (S j)) (kapT k (S j)) r=W -> 16336*W=massR k j -> zeroL k j u -> valueAt d r u 0<=APz (dP d).
Proof.
 intros K D El Ek Ep Em E N. pose proof (lin3e40_w4.lamT_ge (S j)) as L.
 pose proof (mass_up k j (lamT (S j)^Z.of_nat u) 4096 (4095*8*16336) K ltac:(lia) ltac:(apply Z.pow_nonneg;lia) N) as M.
 pose proof (lin3i43_cut.mass_at d r u 0 D (Nat.le_0_l _)) as V. rewrite El,Ek,Em,lin3i43_cut.gain_zero in V. rewrite <-E in M.
 assert (M2:4096*(lamT (S j)^Z.of_nat u*W)<=4095*(8*((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))))).
 { revert M. generalize (lamT (S j)^Z.of_nat u) ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))). clear. intros a b M.
   replace (a*(16336*W)) with (16336*(a*W)) in M by ring. lia. }
 rewrite <-V in M2. unfold vL in M2.
 rewrite Ep. rewrite (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k (S (S j)) ltac:(lia))).
 exact (zero_alg (lamT (S j)) _ _ (kapT k (S j)) _ L (lin3e305_room.kap_all k (S j) ltac:(lia)) (Nat2Z.is_nonneg _) (size_pow _ (size_ge k j K)) M2).
Qed.
Theorem corn_line k j U1 K1 W : (7<=k)%nat -> 16336*W=massR k j -> cornL k j U1 K1 ->
 2^39*(lamT (S j)^7*(cfL (lamT (S (S j))) U1 K1*(cfL (lamT (S j)) 4 1*W)))*1<=4^Z.of_nat (PL k (S (S j))).
Proof.
 intros K E H. pose proof (proj2 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B. rewrite <-E in B.
 pose proof (lin3w11_rows.gain_nn _ U1 K1 (lin3e40_w4.lamT_ge (S (S j)))) as G. pose proof (lin3e40_w4.lamT_ge (S j)) as L.
 rewrite (size_unit k j),cf41. change (cfL (lamT (S (S j))) U1 K1) with (gainAt (lamT (S (S j))) U1 K1). unfold cornL in H.
 assert (M:0<=muL (lamT (S j))) by (unfold muL;lia). assert (P7:0<=lamT (S j)^7) by (apply Z.pow_nonneg;lia). assert (P3:0<=lamT (S j)^3) by (apply Z.pow_nonneg;lia).
 assert (T:0<=2^39) by (apply Z.pow_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
 revert B G M P7 P3 T C. generalize (gainAt (lamT (S (S j))) U1 K1). generalize (KU k j) (unitR k j) (muL (lamT (S j))) (lamT (S j)^7) (lamT (S j)^3) (cR j) (base_power k) (2^39).
 clear. intros ku u m p7 p3 c w t g B G M P7 P3 T C.
 assert (A:(t*(p7*(g*(m*p3))))*(16336*W)<=(t*(p7*(g*(m*p3))))*(ku*u)) by (apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;assumption|exact B]).
 replace (t*(p7*(g*(m*p3)))*(16336*W)) with (16336*(t*(p7*(g*(m*p3*W))))) in A by ring.
 replace (t*(p7*(g*(m*p3)))*(ku*u)) with (t*(p7*(g*(m*p3*ku)))*u) in A by ring.
 replace (16336*(c*w)*u) with (16336*(c*u*w)) in C by ring. lia.
Qed.
Definition highLT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (16336,4) (topU j X)) (mulD (gD j U I) (kL k j)).
Definition zeroLT (k j:nat) (U X:Z) : bool := (0<=?X) && leS (mulU (1,12) (mulU (zpU (lxU (S j)) U) (kU k j))) (mulD (4095*16336,3) (topD j X)).
Definition cornLT (k j:nat) (U I X:Z) : bool :=
 (0<=?X) && leS (mulU (1,39) (mulU (powU (lxU (S j)) 7) (mulU (gU (S j) U I) (mulU (mulU (mxU (lxU (S j))) (powU (lxU (S j)) 3)) (kU k j)))))
  (mulD (16336,0) (mulD (1,36+16*Z.of_nat j) (1,X))).
Theorem high_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> highLT k j U I X=true -> highL k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold highL. change (16336*16) with (16336*2^4).
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 exact (leS_bounds _ _ _ _ (mulU_ok (16336*2^4) _ _ _ ltac:(vm_compute;discriminate) N (lit_ub 16336 4 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K)) T).
Qed.
Theorem zero_testL k j u U X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> zeroLT k j U X=true -> zeroL k j u.
Proof.
 intros K EX EH T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold zeroL. assert (U0:0<=U) by lia. rewrite EH.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (pn (lamT (S j)) U (lam0 _)) as L0.
 change 4096 with (2^12). change (4095*8*16336) with (4095*16336*2^3).
 exact (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 12) (Z.mul_nonneg_nonneg _ _ L0 K0) (UB_two 12 ltac:(lia))
   (mulU_ok _ _ _ _ L0 K0 (zpU_ok _ _ _ (lam0 _) U0 (lxU_ok _)) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb (4095*16336) 3 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
Theorem corn_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> cornLT k j U I X=true -> cornL k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold cornL,cR. rewrite (base_at k X EX).
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (lam0 (S j)) as L0. pose proof (mu0 (S j)) as M0.
 assert (A3:0<=lamT (S j)^3) by exact (pn _ 3 L0). assert (A7:0<=lamT (S j)^7) by exact (pn _ 7 L0).
 assert (B1:0<=muL (lamT (S j))*lamT (S j)^3) by exact (Z.mul_nonneg_nonneg _ _ M0 A3).
 assert (B2:0<=muL (lamT (S j))*lamT (S j)^3*KU k j) by exact (Z.mul_nonneg_nonneg _ _ B1 K0).
 pose proof (gain0 (S j) u i) as G0. pose proof (Z.mul_nonneg_nonneg _ _ G0 B2) as B3.
 refine (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 39) (Z.mul_nonneg_nonneg _ _ A7 B3) (UB_two 39 ltac:(lia))
   (mulU_ok _ _ _ _ A7 B3 (powU_ok _ _ 7 L0 (lxU_ok _)) (mulU_ok _ _ _ _ G0 B2 (gU_ok (S j) u i U I L EU EI)
     (mulU_ok _ _ _ _ B1 K0 (mulU_ok _ _ _ _ M0 A3 (mxU_ok _ _ (lxU_ok _)) (powU_ok _ _ 3 L0 (lxU_ok _))) (kU_ok k j K)))))
   (mulD_ok 16336 _ _ _ _ (mulD_ok _ _ _ _ (LB_two _ _) (LB_two X X0))) T).
 - exact (lit_lb 16336 0 ltac:(lia) ltac:(lia)).
 - lia.
Qed.
