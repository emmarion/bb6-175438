(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e39_to_w08_pow e516_to_e715_compare e565_to_exv_law e774_to_xf2_cut e83_to_e89_tokj exd_to_xx0_root exv_to_exv_rows
 exw_to_xz3_num.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Notation KU := lin3w11_mass.KU.
Local Notation KL := lin3w11_mass.KL.
Local Notation cR := lin3w11_mass.cR.
Local Notation pK := lin3e83_law.pK.

Module lin3xw9_num.
(* The four top prices as integer inequalities in k, proved for every k by a fourth-power induction.
   The tests are lin3w11_rows.safeN (row under its ceiling up to a date) and highN (row over its toll at a date). At the top rows (depth d = 0, 1, 2: row
   j = k-5-d at date 48, 206, 837; depth 3: row j = k-8 at date 3364) they read, with l = lamT (S j), p = pK k:
    safeN k j h : 4097 * muL l^(h/2) l^(h-h/2) * KU k j <= 1024 * (l-1) * 2^(36+16j) * 2^p, KU k j = 2^(34j) * prod_{i<=j} lamT i^15 * KHI2 k
    highN k j h : 16 * l * 2^(36+16j) * 2^p <= muL l^(h/2) l^(h-h/2) * KL k j, KL k j = (2^24 1022)^j * prod_{i<=j} lamT i^15 * KLO2 k
   with KHI2 k = KH * (87 + 30 4^k), KLO2 k = KLc * (87 + 30 4^k) (KH, KLc integers of 756 bits that do not depend on k) and 2^p(k+1) = 2^11 (2^p(k))^4.
   Going from (k, row j) to (k+1, row j+1) at the same date raises both sides to the fourth power up to factors without k: lamT (j+2) <= 16 lamT (j+1)^4,
   lamT (j+2) - 1 >= 16 (lamT (j+1) - 1)^4, and ku_four, kl_four for KU and KL. The surrogates SA <= SB (with a spare factor 2^c) and TA <= TB (spare
   2^(2j)) therefore pass from one level to the next as soon as one closed integer inequality holds (s_cond, t_cond). lin3xw9_base proves the first
   levels and the closed conditions. *)
(* ---- the tower *)
Import lin3e27_geo lin3e39_inst.
Local Notation KHI2 := lin3h87_block.KHI2.
Local Notation KLO2 := lin3h87_block.KLO2.
Local Opaque lamT.
Lemma lam_ge i : 2<=lamT i. Proof. exact (lin3e40_w4.lamT_ge i). Qed.
Lemma lam_S i : lamT (S i)=(lamT i*(4*lamT i-3))^2. Proof. reflexivity. Qed.
Lemma lam_up i : lamT (S i)<=16*lamT i^4.
Proof. rewrite lam_S. pose proof (lam_ge i). set (l:=lamT i). nia. Qed.
Lemma lam_dn i : 16*(lamT i-1)^4<=lamT (S i)-1.
Proof. rewrite lam_S. pose proof (lam_ge i). set (l:=lamT i). assert (0<=40*l^3-87*l^2+64*l-17) by nia. nia. Qed.
Lemma lam_dn15 i : 15*lamT i^4<=lamT (S i).
Proof. rewrite lam_S. pose proof (lin3w11_mass.lam_big i). change (2^20) with 1048576 in H. set (l:=lamT i) in *. nia. Qed.

(* ---- the two constants that depend on k are integers without k times 87 + 30 4^k *)
Definition KH : Z := lin3h78_sharp.fHi lam2*((muL lam2*lam2^2)*(lin3h78_sharp.mHi*(17*(2^50*(1479*1021^3))*9601))).
Definition KLc : Z := lin3h78_sharp.fLo lam2*((muL lam2*lam2^2)*(lin3h78_sharp.mLo*(17*(2^50*(1479*1021^3))*9600))).
Lemma kh_form k : KHI2 k=KH*(87+30*4^Z.of_nat k).
Proof. unfold lin3h87_block.KHI2,KH. rewrite lin3exd_stop.Yq_closed. ring. Qed.
Lemma kl_form k : KLO2 k=KLc*(87+30*4^Z.of_nat k).
Proof. unfold lin3h87_block.KLO2,KLc. rewrite lin3exd_stop.Yq_closed. ring. Qed.
Local Opaque KH KLc lin3h87_block.KHI2 lin3h87_block.KLO2.
Lemma kh_pos : 0<KH. Proof. vm_compute. reflexivity. Qed.
Lemma kl_pos : 0<KLc. Proof. vm_compute. reflexivity. Qed.
Lemma four_pos k : 0<4^Z.of_nat k. Proof. apply Z.pow_pos_nonneg;lia. Qed.
Lemma khi_pos k : 0<KHI2 k. Proof. rewrite kh_form. pose proof kh_pos. pose proof (four_pos k). nia. Qed.
Lemma klo_pos k : 0<KLO2 k. Proof. rewrite kl_form. pose proof kl_pos. pose proof (four_pos k). clear - H H0;nia. Qed.
Lemma four_S k : 4^Z.of_nat (S k)=4*4^Z.of_nat k. Proof. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. Qed.
Lemma khi_S k : KHI2 (S k)<=4*KHI2 k.
Proof. rewrite !kh_form,four_S. pose proof kh_pos. pose proof (four_pos k). nia. Qed.
Lemma klo_S k : KLO2 k<=KLO2 (S k).
Proof. rewrite !kl_form,four_S. pose proof kl_pos. pose proof (four_pos k). nia. Qed.
Lemma two_six k : 4^Z.of_nat k*(4^Z.of_nat k*4^Z.of_nat k)=2^(6*Z.of_nat k).
Proof. replace (6*Z.of_nat k) with (2*Z.of_nat k+(2*Z.of_nat k+2*Z.of_nat k)) by lia. rewrite !Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. Qed.
Lemma khi_cube k : 27000*2^(6*Z.of_nat k)*KH^3<=KHI2 k^3.
Proof.
 rewrite kh_form,<-two_six. pose proof kh_pos. pose proof (four_pos k). set (x:=4^Z.of_nat k) in *. set (a:=KH) in *.
 assert (A:a*(30*x)<=a*(87+30*x)) by nia. assert (B:0<=a*(30*x)) by (clear - H a x; nia).
 pose proof (Z.pow_le_mono_l _ _ 3 (conj B A)). replace (27000*(x*(x*x))*a^3) with ((a*(30*x))^3) by ring. lia.
Qed.
Lemma klo_cube k : KLO2 k^3<=(117*KLc)^3*2^(6*Z.of_nat k).
Proof.
 rewrite kl_form,<-two_six. pose proof kl_pos. pose proof (four_pos k). set (x:=4^Z.of_nat k) in *. set (a:=KLc) in *.
 assert (A:a*(87+30*x)<=117*a*x) by (clear - H H0 a x; nia). assert (B:0<=a*(87+30*x)) by (clear - H a x; nia).
 pose proof (Z.pow_le_mono_l _ _ 3 (conj B A)). replace ((117*a)^3*(x*(x*x))) with ((117*a*x)^3) by ring. (clear - H1 a x; lia).
Qed.
Lemma ku_pos k j : 0<KU k j.
Proof. induction j as [|j IH];cbn [lin3w11_mass.KU];[exact (khi_pos k)|]. pose proof (lam_ge (S j)). assert (0<lamT (S j)^15) by (apply Z.pow_pos_nonneg;lia). nia. Qed.
Lemma kl_pos' k j : 0<KL k j.
Proof. induction j as [|j IH];cbn [lin3w11_mass.KL];[exact (klo_pos k)|]. pose proof (lam_ge (S j)). assert (0<lamT (S j)^15) by (apply Z.pow_pos_nonneg;lia). nia. Qed.

(* ---- KU and KL of row j+1 against the fourth power of row j *)
Theorem ku_four k k' j : KU k' (S j)*KHI2 k^4*2^(42*Z.of_nat j)<=2^34*lamT 1^15*KHI2 k'*KU k j^4.
Proof.
 induction j as [|j IH].
 - cbn [lin3w11_mass.KU]. change (42*Z.of_nat 0) with 0. lia.
 - change (KU k' (S (S j))) with (2^34*lamT (S (S j))^15*KU k' (S j)). change (KU k (S j)) with (2^34*lamT (S j)^15*KU k j).
   pose proof (lam_up (S j)) as U. pose proof (lam_ge (S j)) as L. pose proof (lam_ge (S (S j))) as L'.
   assert (U15:lamT (S (S j))^15<=(16*lamT (S j)^4)^15) by (apply Z.pow_le_mono_l;lia).
   replace (42*Z.of_nat (S j)) with (42*Z.of_nat j+42) by lia. rewrite Z.pow_add_r by (first [clear - L L'; lia | clear; lia | lia]).
   pose proof (ku_pos k' (S j)). pose proof (ku_pos k j). pose proof (khi_pos k). pose proof (khi_pos k').
   assert (P42:0<2^(42*Z.of_nat j)) by (apply Z.pow_pos_nonneg;(first [clear - H H0 H1 H2 IH L L'; lia | clear; lia | lia])).
   set (m:=lamT (S j)) in *. set (m':=lamT (S (S j))) in *. set (V:=KU k' (S j)) in *. set (W:=KU k j) in *. set (G:=KHI2 k) in *. set (G':=KHI2 k') in *.
   set (A:=2^(42*Z.of_nat j)) in *. set (T:=lamT 1^15) in *. clearbody m m' V W G G' A T.
   assert (Q:0<=V*G^4*A) by (apply Z.mul_nonneg_nonneg;[|lia];apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   apply Z.le_trans with (2^34*(16*m^4)^15*2^42*(V*G^4*A)).
   + replace (2^34*m'^15*V*G^4*(A*2^42)) with (2^34*2^42*(V*G^4*A)*m'^15) by ring.
     replace (2^34*(16*m^4)^15*2^42*(V*G^4*A)) with (2^34*2^42*(V*G^4*A)*(16*m^4)^15) by ring.
     apply Z.mul_le_mono_nonneg_l;[(clear - H H0 H1 L L' P42;lia)|exact U15].
   + apply Z.le_trans with (2^34*(16*m^4)^15*2^42*(2^34*T*G'*W^4)).
     * apply Z.mul_le_mono_nonneg_l;[|exact IH]. apply Z.mul_nonneg_nonneg;[|lia]. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg. (clear - H0 H1 L L' U15; nia).
     * apply Z.eq_le_incl. ring.
Qed.
Definition HL : Z := 2^72*1022^3.
Theorem kl_four k k' j : KL k j^4*(2^24*1022*lamT 1^15)*KLO2 k'*15^(15*Z.of_nat j)<=KL k' (S j)*KLO2 k^4*HL^Z.of_nat j.
Proof.
 induction j as [|j IH].
 - cbn [lin3w11_mass.KL]. change (15*Z.of_nat 0) with 0. change (Z.of_nat 0) with 0. lia.
 - change (KL k' (S (S j))) with (2^24*1022*lamT (S (S j))^15*KL k' (S j)). change (KL k (S j)) with (2^24*1022*lamT (S j)^15*KL k j).
   pose proof (lam_dn15 (S j)) as U. pose proof (lam_ge (S j)) as L.
   assert (U15:(15*lamT (S j)^4)^15<=lamT (S (S j))^15) by (apply Z.pow_le_mono_l;split;[apply Z.mul_nonneg_nonneg;[(clear; lia)|apply Z.pow_nonneg;(clear - L; lia)]|exact U]).
   replace (15*Z.of_nat (S j)) with (15*Z.of_nat j+15) by (clear; lia). replace (Z.of_nat (S j)) with (Z.of_nat j+1) by (clear; lia). rewrite (Z.pow_add_r 15 (15*Z.of_nat j) 15),(Z.pow_add_r HL (Z.of_nat j) 1) by (first [clear - L U15; (clear; lia) | clear; lia | lia]).
   pose proof (kl_pos' k' (S j)). pose proof (kl_pos' k j). pose proof (klo_pos k). pose proof (klo_pos k').
   assert (P15:0<15^(15*Z.of_nat j)) by (apply Z.pow_pos_nonneg;(first [clear - H0 H1 H2 L U15; (first [clear - L U15; lia | clear; lia | lia]) | clear; lia | lia])). assert (PH:0<HL^Z.of_nat j) by (apply Z.pow_pos_nonneg;[vm_compute;reflexivity|(clear; lia)]).
   assert (T0:0<lamT 1^15) by (apply Z.pow_pos_nonneg;[pose proof (lam_ge 1);(clear - H3; lia)|(clear; lia)]).
   set (m:=lamT (S j)) in *. set (m':=lamT (S (S j))) in *. set (V:=KL k' (S j)) in *. set (W:=KL k j) in *. set (G:=KLO2 k) in *. set (G':=KLO2 k') in *.
   set (R:=15^(15*Z.of_nat j)) in *. set (Hj:=HL^Z.of_nat j) in *. set (T:=lamT 1^15) in *. clearbody m m' V W G G' R Hj T.
   assert (M60:0<=m^60) by (apply Z.pow_nonneg;lia).
   apply Z.le_trans with (2^24*1022*15^15*m^60*HL*(W^4*(2^24*1022*T)*G'*R)).
   + apply Z.eq_le_incl. unfold HL. ring.
   + apply Z.le_trans with (2^24*1022*15^15*m^60*HL*(V*G^4*Hj)).
     * apply Z.mul_le_mono_nonneg_l;[|exact IH]. unfold HL. (clear; lia).
     * replace (2^24*1022*15^15*m^60*HL*(V*G^4*Hj)) with (2^24*1022*HL*(V*G^4*Hj)*(15*m^4)^15) by ring.
       replace (2^24*1022*m'^15*V*G^4*(Hj*HL^1)) with (2^24*1022*HL*(V*G^4*Hj)*m'^15) by ring.
       apply Z.mul_le_mono_nonneg_l;[|exact U15]. assert (0<=V*G^4*Hj) by (apply Z.mul_nonneg_nonneg;[|lia];apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]). unfold HL. (clear - H PH; lia).
Qed.

(* ---- the abstract fourth-power steps *)
Local Ltac nn := repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia.
Lemma s_step_alg (l l' Lh Lh' U U' G G' T W W' C P Z A F:Z) :
 2<=l -> 0<=Lh -> 0<=Lh' -> 0<=U -> 0<=U' -> 0<G -> 0<=G' -> 0<=T -> 0<W -> 0<C -> 0<P -> 0<Z -> 0<A -> 0<=F ->
 4097*(P*Lh*U*Z)<=1024*((l-1)*C*W) -> Lh'<=F*Lh^4 -> 16*(l-1)^4<=l'-1 -> U'*G^4*A<=2^34*T*G'*U^4 -> G'<=4*G -> W'=2^11*W^4 ->
 1024^3*C^4*F*2^36*T<=16*2^27*C*A*G^3*4097^3*P^3*Z^3 ->
 4097*(P*Lh'*U'*Z)<=1024*((l'-1)*(2^16*C)*W').
Proof.
 intros l2 h0 h0' u0 u0' g0 g0' t0 w0 c0 p0 z0 a0 f0 IH H1 H2 H3 H4 H5 Key.
 set (Q:=G^4*A*4097^3*P^3*Z^3). assert (Q0:0<Q) by (unfold Q;repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;(first [clear - a0 g0 p0 z0; lia | clear - g0; lia | clear; lia | clear - a0; lia | clear - p0; lia | clear - z0; lia | lia])).
 apply (Z.mul_le_mono_pos_r _ _ Q Q0).
 assert (I4:(4097*(P*Lh*U*Z))^4<=(1024*((l-1)*C*W))^4) by (apply Z.pow_le_mono_l;split;[repeat apply Z.mul_nonneg_nonneg;(clear - h0 p0 u0 z0;lia)|exact IH]).
 assert (S1:4097*(P*Lh'*U'*Z)*Q<=4097^4*P^4*Z^4*(F*Lh^4)*(2^34*T*G'*U^4)).
 { replace (4097*(P*Lh'*U'*Z)*Q) with (4097^4*P^4*Z^4*Lh'*(U'*G^4*A)) by (unfold Q;ring).
   apply Z.mul_le_mono_nonneg;[nn|apply Z.mul_le_mono_nonneg_l;[nn|exact H1]|nn|exact H3]. }
 assert (S2:4097^4*P^4*Z^4*(F*Lh^4)*(2^34*T*G'*U^4)<=(4097*(P*Lh*U*Z))^4*(F*2^36*T*G)).
 { replace ((4097*(P*Lh*U*Z))^4*(F*2^36*T*G)) with ((4097^4*P^4*Z^4*F*Lh^4*2^34*T*U^4)*(4*G)) by ring.
   replace (4097^4*P^4*Z^4*(F*Lh^4)*(2^34*T*G'*U^4)) with ((4097^4*P^4*Z^4*F*Lh^4*2^34*T*U^4)*G') by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(first [clear - f0 h0 p0 t0 u0 z0; lia | clear; lia | clear - p0; lia | clear - z0; lia | clear - f0; lia | clear - h0; lia | clear - t0; lia | clear - u0; lia | lia])|exact H4]. }
 assert (S3:(4097*(P*Lh*U*Z))^4*(F*2^36*T*G)<=(1024*((l-1)*C*W))^4*(F*2^36*T*G)) by (apply Z.mul_le_mono_nonneg_r;[repeat apply Z.mul_nonneg_nonneg;(first [clear - f0 g0 t0; lia | clear - f0; lia | clear; lia | clear - t0; lia | clear - g0; lia | lia])|exact I4]).
 assert (S4:(1024*((l-1)*C*W))^4*(F*2^36*T*G)<=(1024*(l-1)^4*W^4*G)*(16*2^27*C*A*G^3*4097^3*P^3*Z^3)).
 { replace ((1024*((l-1)*C*W))^4*(F*2^36*T*G)) with ((1024*(l-1)^4*W^4*G)*(1024^3*C^4*F*2^36*T)) by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(first [clear - g0 l2 w0; lia | clear; lia | clear - l2; lia | clear - w0; lia | clear - g0; lia | lia])|exact Key]. }
 assert (S5:(1024*(l-1)^4*W^4*G)*(16*2^27*C*A*G^3*4097^3*P^3*Z^3)<=1024*((l'-1)*(2^16*C)*W')*Q).
 { rewrite H5. replace ((1024*(l-1)^4*W^4*G)*(16*2^27*C*A*G^3*4097^3*P^3*Z^3)) with ((1024*2^27*C*W^4*Q)*(16*(l-1)^4)) by (unfold Q;ring).
   replace (1024*((l'-1)*(2^16*C)*(2^11*W^4))*Q) with ((1024*2^27*C*W^4*Q)*(l'-1)) by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(first [clear - a0 c0 g0 p0 w0 z0; lia | clear; lia | clear - c0; lia | clear - w0; lia | clear - g0; lia | clear - a0; lia | clear - p0; lia | clear - z0; lia | lia])|exact H2]. }
 exact (Z.le_trans _ _ _ S1 (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 (Z.le_trans _ _ _ S4 S5)))).
Qed.
Lemma t_step_alg (l l' Mh Mh' V V' G G' c1 R Hj W W' C P E F:Z) :
 2<=l -> 0<=Mh -> 0<=V -> 0<=V' -> 0<G -> 0<=G' -> 0<=c1 -> 0<=R -> 0<Hj -> 0<W -> 0<C -> 0<P -> 0<E -> 0<=F ->
 16*(l*C*W)*E<=P*Mh*V -> l'<=16*l^4 -> F*Mh^4<=Mh' -> V^4*c1*G'*R<=V'*G^4*Hj -> G<=G' -> W'=2^11*W^4 ->
 2^37*Hj*G^3*P^3<=F*c1*R*2^16*C^3*E^3 ->
 16*(l'*(2^16*C)*W')*(4*E)<=P*Mh'*V'.
Proof.
 intros l2 m0 v0 v0' g0 g0' c0 r0 h0 w0 cc0 p0 e0 f0 IH H1 H2 H3 H4 H5 Key.
 set (Q:=G^4*Hj*P^3). assert (Q0:0<Q) by (unfold Q;repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;(clear - g0 h0 p0;lia)).
 apply (Z.mul_le_mono_pos_r _ _ Q Q0).
 assert (I4:(16*(l*C*W)*E)^4<=(P*Mh*V)^4) by (apply Z.pow_le_mono_l;split;[repeat apply Z.mul_nonneg_nonneg;(clear - cc0 e0 l2 w0;lia)|exact IH]).
 assert (S1:16*(l'*(2^16*C)*W')*(4*E)*Q<=(2^37*C*E*W^4*Q)*l^4).
 { rewrite H5. replace (16*(l'*(2^16*C)*(2^11*W^4))*(4*E)*Q) with ((2^33*C*E*W^4*Q)*l') by ring.
   replace ((2^37*C*E*W^4*Q)*l^4) with ((2^33*C*E*W^4*Q)*(16*l^4)) by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(first [clear - cc0 e0 g0 h0 p0 w0; lia | clear; lia | clear - cc0; lia | clear - e0; lia | clear - w0; lia | clear - g0; lia | clear - h0; lia | clear - p0; lia | lia])|exact H1]. }
 assert (S2:(2^37*C*E*W^4*Q)*l^4<=(F*c1*R*2^16*C^3*E^3)*(C*E*W^4*G')*l^4).
 { replace ((2^37*C*E*W^4*Q)*l^4) with ((C*E*W^4*l^4)*(2^37*Hj*G^3*P^3)*G) by (unfold Q;ring).
   replace ((F*c1*R*2^16*C^3*E^3)*(C*E*W^4*G')*l^4) with ((C*E*W^4*l^4)*(F*c1*R*2^16*C^3*E^3)*G') by ring.
   apply Z.mul_le_mono_nonneg;[nn|apply Z.mul_le_mono_nonneg_l;[nn|exact Key]|(clear - g0; lia)|exact H4]. }
 assert (S3:(F*c1*R*2^16*C^3*E^3)*(C*E*W^4*G')*l^4=(F*c1*G'*R)*(16*(l*C*W)*E)^4) by ring.
 assert (S4:(F*c1*G'*R)*(16*(l*C*W)*E)^4<=(F*c1*G'*R)*(P*Mh*V)^4).
 { apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;(clear - c0 f0 g0' r0;lia)|exact I4]. }
 assert (S5:(F*c1*G'*R)*(P*Mh*V)^4<=P*Mh'*V'*Q).
 { apply Z.le_trans with (P^4*(F*Mh^4)*(V^4*c1*G'*R)).
   - apply Z.eq_le_incl. ring.
   - apply Z.le_trans with (P^4*Mh'*(V'*G^4*Hj)).
     + apply Z.mul_le_mono_nonneg;[nn|apply Z.mul_le_mono_nonneg_l;[nn|exact H2]|nn|exact H3].
     + apply Z.eq_le_incl. unfold Q. ring. }
 rewrite S3 in S2. exact (Z.le_trans _ _ _ S1 (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S4 S5))).
Qed.

(* ---- the surrogates: SA <= SB gives safeN, TA <= TB gives highN *)
Definition SA (e h:nat) (c:Z) (j:nat) : Z := 4097*(4^Z.of_nat (h/2)*lamT (S j)^Z.of_nat h*KU (j+e) j*2^c).
Definition SB (e j:nat) : Z := 1024*((lamT (S j)-1)*cR j*2^pK (j+e)).
Definition TA (j:nat) : Z := 16*(lamT (S j)*cR j*2^pK (j+8))*2^(2*Z.of_nat j).
Definition TB (h j:nat) : Z := 4^Z.of_nat (h/2)*(lamT (S j)-1)^Z.of_nat h*KL (j+8) j.
(* The closed conditions (without k): one per depth, and one for depth 3. *)
Definition s_cond (e h:nat) (c:Z) : Prop :=
 2^143*(2^Z.of_nat h)^4*lamT 1^15<=(2^c)^3*(2^Z.of_nat (h/2))^6*(2^Z.of_nat e)^6*27000*KH^3*4097^3.
Definition t_cond (h:nat) : Prop := 2^85*(117*KLc)^3*(4^Z.of_nat (h/2))^3<=(2^Z.of_nat h)^4*(2^24*1022*lamT 1^15)*2^124.

Lemma cR_S j : cR (S j)=2^16*cR j.
Proof. unfold lin3w11_mass.cR. rewrite Nat2Z.inj_succ,<-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma cR_form j : cR j=2^36*(2^Z.of_nat j)^16.
Proof. unfold lin3w11_mass.cR. rewrite Z.pow_add_r,<-Z.pow_mul_r by lia. f_equal. f_equal. lia. Qed.
Lemma four_half (i:nat) : 4^Z.of_nat i=(2^Z.of_nat i)^2.
Proof. rewrite <-Z.pow_mul_r by lia. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma pow_up (l l':Z) (h:nat) : 0<=l' -> 0<=l -> l'<=16*l^4 -> l'^Z.of_nat h<=(2^Z.of_nat h)^4*(l^Z.of_nat h)^4.
Proof.
 intros A B C. apply Z.le_trans with ((16*l^4)^Z.of_nat h);[apply Z.pow_le_mono_l;lia|].
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia. change 16 with (2^4). rewrite <-!Z.pow_mul_r by lia.
 replace (4*Z.of_nat h) with (Z.of_nat h*4) by lia. lia.
Qed.

Lemma s_key (X H2 I2 Zc E2 T G K0 C:Z) : 0<X -> 0<=T -> 0<=G -> 0<=Zc -> 0<=I2 -> 0<=E2 -> 0<=H2 -> 0<K0 -> C=2^36*X^16 ->
 2^143*H2^4*T<=Zc^3*I2^6*E2^6*27000*K0^3*4097^3 -> 27000*X^6*E2^6*K0^3<=G^3 ->
 1024^3*C^4*H2^4*2^36*T<=16*2^27*C*X^42*G^3*4097^3*(I2^2)^3*Zc^3.
Proof.
 intros x0 t0 g0 z0 i0 e0 h0 k0 EC Cd G3. subst C.
 apply Z.le_trans with (2^67*X^64*(Zc^3*I2^6*E2^6*27000*K0^3*4097^3)).
 - replace (1024^3*(2^36*X^16)^4*H2^4*2^36*T) with (2^67*X^64*(2^143*H2^4*T)) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact Cd].
 - replace (2^67*X^64*(Zc^3*I2^6*E2^6*27000*K0^3*4097^3)) with ((2^67*X^58*Zc^3*I2^6*4097^3)*(27000*X^6*E2^6*K0^3)) by ring.
   replace (16*2^27*(2^36*X^16)*X^42*G^3*4097^3*(I2^2)^3*Zc^3) with ((2^67*X^58*Zc^3*I2^6*4097^3)*G^3) by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(first [clear - i0 x0 z0; lia | clear; lia | clear - x0; lia | clear - z0; lia | clear - i0; lia | lia])|exact G3].
Qed.
Lemma t_key (X Hj G c1 C E P F K0 n:Z) : 0<X -> 0<=Hj -> 0<=G -> 0<=c1 -> 0<=P -> 0<=K0 -> C=2^36*X^16 -> E=X^2 ->
 Hj<=X^48*15^(15*n) -> G^3<=K0^3*(X^6*2^48) -> 2^85*K0^3*P^3<=F*c1*2^124 -> 0<=n ->
 2^37*Hj*G^3*P^3<=F*c1*15^(15*n)*2^16*C^3*E^3.
Proof.
 intros x0 h0 g0 c0 p0 k0 EC EE HY G3 Cd N. subst C E. assert (y0:0<=15^(15*n)) by (apply Z.pow_nonneg;lia). set (Y:=15^(15*n)) in *.
 apply Z.le_trans with (2^37*(X^48*Y)*(K0^3*(X^6*2^48))*P^3).
 - apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.mul_le_mono_nonneg;[(clear - h0 x0;lia)|apply Z.mul_le_mono_nonneg_l;[(clear;lia)|exact HY]|apply Z.pow_nonneg;(clear - g0;lia)|exact G3].
 - replace (2^37*(X^48*Y)*(K0^3*(X^6*2^48))*P^3) with ((X^54*Y)*(2^85*K0^3*P^3)) by ring.
   replace (F*c1*Y*2^16*(2^36*X^16)^3*(X^2)^3) with ((X^54*Y)*(F*c1*2^124)) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|lia]|exact Cd].
Qed.
Lemma six_split (j e:nat) : 2^(6*Z.of_nat (j+e))=(2^Z.of_nat j)^6*(2^Z.of_nat e)^6.
Proof. rewrite Nat2Z.inj_add,<-!Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. Qed.

Lemma pow_dnZ (l l' n:Z) : 0<=n -> 2<=l -> 16*(l-1)^4<=l'-1 -> (2^n)^4*((l-1)^n)^4<=(l'-1)^n.
Proof.
 intros N A C. apply Z.le_trans with ((16*(l-1)^4)^n);[|apply Z.pow_le_mono_l;split;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact C]].
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia. change 16 with (2^4). rewrite <-!Z.pow_mul_r by lia.
 replace (4*n) with (n*4) by lia. lia.
Qed.

Theorem s_all e h c : (1<=e)%nat -> 0<=c -> s_cond e h c -> SA e h c 0<=SB e 0 -> forall j,SA e h c j<=SB e j.
Proof.
 intros E C0 Cd B j. induction j as [|j IH];[exact B|]. unfold SA,SB in *. rewrite cR_S.
 replace (S j+e)%nat with (S (j+e)) by lia.
 pose proof (lam_ge (S j)) as L. pose proof (lam_ge (S (S j))) as L'. pose proof (lam_ge 1) as L1.
 eapply (s_step_alg (lamT (S j)) (lamT (S (S j))) (lamT (S j)^Z.of_nat h) _ (KU (j+e) j) _ (KHI2 (j+e)) (KHI2 (S (j+e))) (lamT 1^15) (2^pK (j+e)) _ _ _ _ ((2^Z.of_nat j)^42) ((2^Z.of_nat h)^4)).
 - lia.
 - apply Z.pow_nonneg;lia.
 - apply Z.pow_nonneg;lia.
 - apply Z.lt_le_incl,ku_pos.
 - apply Z.lt_le_incl,ku_pos.
 - apply khi_pos.
 - apply Z.lt_le_incl,khi_pos.
 - apply Z.pow_nonneg;lia.
 - apply Z.pow_pos_nonneg;[lia|unfold lin3e83_law.pK;lia].
 - unfold lin3w11_mass.cR. apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;[apply Z.pow_pos_nonneg|];lia.
 - apply Z.pow_nonneg. apply Z.pow_nonneg. lia.
 - exact IH.
 - apply pow_up;[lia|lia|apply lam_up].
 - apply lam_dn.
 - replace ((2^Z.of_nat j)^42) with (2^(42*Z.of_nat j)) by (rewrite <-Z.pow_mul_r by lia;f_equal;lia). exact (ku_four (j+e) (S (j+e)) j).
 - apply khi_S.
 - apply lin3exw_seq.power_step. lia.
 - pose proof (khi_cube (j+e)) as G3. rewrite six_split in G3. rewrite four_half.
   eapply (s_key _ _ _ _ (2^Z.of_nat e) _ _ KH).
   + apply Z.pow_pos_nonneg;(clear; lia).
   + apply Z.pow_nonneg;(clear - L1; lia).
   + apply Z.lt_le_incl,khi_pos.
   + apply Z.pow_nonneg;(clear; lia).
   + apply Z.pow_nonneg;(clear; lia).
   + apply Z.pow_nonneg;(clear; lia).
   + apply Z.pow_nonneg;(clear; lia).
   + exact kh_pos.
   + apply cR_form.
   + exact Cd.
   + refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) G3). ring.
Qed.
Lemma hl_le : HL<=2^48*15^15. Proof. vm_compute. discriminate. Qed.
Lemma pow_mul_le (H A B n:Z) : 0<=n -> 0<=H -> H<=A*B -> H^n<=A^n*B^n.
Proof. intros N H0 L. rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. lia. Qed.
Lemma hl_pow (n:Z) : 0<=n -> HL^n<=(2^n)^48*15^(15*n).
Proof.
 intro N. replace ((2^n)^48) with ((2^48)^n) by (rewrite <-!Z.pow_mul_r by lia;f_equal;lia). rewrite Z.pow_mul_r by lia.
 apply pow_mul_le;[exact N|unfold HL;lia|exact hl_le].
Qed.
Lemma two_pos (n:nat) : 0<2^Z.of_nat n. Proof. apply Z.pow_pos_nonneg;lia. Qed.
Lemma hl_nn (n:Z) : 0<=HL^n. Proof. apply Z.pow_nonneg. unfold HL. lia. Qed.
Lemma c1_nn : 0<=2^24*1022*lamT 1^15. Proof. pose proof (lam_ge 1). assert (0<=lamT 1^15) by (apply Z.pow_nonneg;lia). lia. Qed.
Lemma four_nn (i:nat) : 0<=4^Z.of_nat i. Proof. apply Z.pow_nonneg;lia. Qed.
Lemma k117 : 0<=117*KLc. Proof. pose proof kl_pos. lia. Qed.
Lemma two_sq (n:nat) : 2^(2*Z.of_nat n)=(2^Z.of_nat n)^2. Proof. rewrite <-Z.pow_mul_r by lia. f_equal. lia. Qed.
Local Opaque HL.
Theorem t_all h : t_cond h -> TA 1<=TB h 1 -> forall j,(1<=j)%nat -> TA j<=TB h j.
Proof.
 intros Cd B j J. destruct j as [|j];[lia|]. clear J. induction j as [|j IH];[exact B|].
 assert (EA:TA (S (S j))=16*(lamT (S (S (S j)))*(2^16*cR (S j))*2^pK (S (S j+8)))*(4*2^(2*Z.of_nat (S j)))).
 { unfold TA. rewrite cR_S. replace (2*Z.of_nat (S (S j))) with (2+2*Z.of_nat (S j)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
 rewrite EA. clear EA. change (TB h (S (S j))) with (4^Z.of_nat (h/2)*(lamT (S (S (S j)))-1)^Z.of_nat h*KL (S (S j+8)) (S (S j))).
 pose proof (lam_ge (S (S j))) as L. pose proof (lam_ge (S (S (S j)))) as L'. pose proof (lam_ge 1) as L1.
 assert (HP:0<HL) by (vm_compute;reflexivity).
 eapply (t_step_alg (lamT (S (S j))) (lamT (S (S (S j)))) ((lamT (S (S j))-1)^Z.of_nat h) _ (KL ((S j)+8) (S j)) _ (KLO2 ((S j)+8)) (KLO2 (S ((S j)+8))) (2^24*1022*lamT 1^15) (15^(15*Z.of_nat (S j))) (HL^Z.of_nat (S j))
   (2^pK ((S j)+8)) _ _ _ _ ((2^Z.of_nat h)^4)).
 - lia.
 - apply Z.pow_nonneg;lia.
 - apply Z.lt_le_incl,kl_pos'.
 - apply Z.lt_le_incl,kl_pos'.
 - apply klo_pos.
 - apply Z.lt_le_incl,klo_pos.
 - apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - apply Z.pow_nonneg;lia.
 - apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;[lia|unfold lin3e83_law.pK;lia].
 - unfold lin3w11_mass.cR. apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_nonneg. lia.
 - unfold TA,TB in IH. exact IH.
 - apply lam_up.
 - exact (pow_dnZ _ _ (Z.of_nat h) (Zle_0_nat h) L (lam_dn (S (S j)))).
 - exact (kl_four ((S j)+8) (S ((S j)+8)) (S j)).
 - apply klo_S.
 - apply lin3exw_seq.power_step. lia.
 - pose proof (klo_cube ((S j)+8)) as G3. rewrite six_split in G3. change ((2^Z.of_nat 8)^6) with (2^48) in G3. unfold t_cond in Cd.
   exact (t_key _ _ _ _ _ _ _ _ (117*KLc) (Z.of_nat (S j)) (two_pos _) (hl_nn _) (Z.lt_le_incl _ _ (klo_pos _)) c1_nn (four_nn _) k117 (cR_form (S j)) (two_sq _)
     (hl_pow _ (Zle_0_nat _)) G3 Cd (Zle_0_nat _)).
Qed.
End lin3xw9_num.

Module lin3xw9_base.
(* The first levels and the closed conditions, then the four top tests for every j.
   s_cond / t_cond: five fixed integer inequalities (a few thousand bits), by vm_compute.
   The first levels (row j = 0 at k = 5, 6, 7 for depths 0, 1, 2; row j = 1 at k = 9 for depth 3): lamT 1^64 <= 2^9470 and
   (lamT 2 - 1)^16 >= 2^9533 replace the large powers, the powers of 2 cancel, and what is left is compared by vm_compute.
   Then safeN / highN follow from the surrogates (muL l <= 4l, 4(l-1) <= muL l). *)
Import lin3e27_geo lin3e39_inst.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation SA := lin3xw9_num.SA.
Local Notation SB := lin3xw9_num.SB.
Local Notation TA := lin3xw9_num.TA.
Local Notation TB := lin3xw9_num.TB.
Local Opaque lamT.
Lemma blk_up (x b:Z) (B q r:nat) : 0<=x -> 0<=b -> x^Z.of_nat B<=2^b -> x^Z.of_nat (B*q+r)<=2^(b*Z.of_nat q)*x^Z.of_nat r.
Proof.
 intros X0 b0 H. rewrite Nat2Z.inj_add,Z.pow_add_r,Nat2Z.inj_mul,Z.pow_mul_r,Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact H].
Qed.
Lemma blk_dn (x b:Z) (B q r:nat) : 0<=x -> 0<=b -> 2^b<=x^Z.of_nat B -> 2^(b*Z.of_nat q)*x^Z.of_nat r<=x^Z.of_nat (B*q+r).
Proof.
 intros X0 b0 H. rewrite Nat2Z.inj_add,Z.pow_add_r,Nat2Z.inj_mul,Z.pow_mul_r,Z.pow_mul_r by (clear - b0;lia).
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact H].
Qed.
Lemma two_split (n m:Z) : 0<=m<=n -> 2^n=2^(n-m)*2^m.
Proof. intro M. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma four_two (i:Z) : 0<=i -> 4^i=2^(2*i).
Proof. intro I. rewrite Z.pow_mul_r by lia. reflexivity. Qed.

Theorem s_base_gen e h c (B q r:nat) (b:Z) : h=(B*q+r)%nat -> 0<=b -> 0<=c -> lamT 1^Z.of_nat B<=2^b ->
 2*Z.of_nat (h/2)+b*Z.of_nat q+c<=36+pK e ->
 4097*(lamT 1^Z.of_nat r*KU e 0)<=1024*(lamT 1-1)*2^(36+pK e-(2*Z.of_nat (h/2)+b*Z.of_nat q+c)) -> SA e h c 0<=SB e 0.
Proof.
 intros Eh b0 c0 HB M Fin. unfold lin3xw9_num.SA,lin3xw9_num.SB. change (0+e)%nat with e. unfold lin3w11_mass.cR. change (36+16*Z.of_nat 0) with 36.
 pose proof (lin3e40_w4.lamT_ge 1) as L1. pose proof (lin3xw9_num.ku_pos e 0) as K0. assert (P0:0<=pK e) by (unfold lin3e83_law.pK;apply Zle_0_nat).
 set (m:=2*Z.of_nat (h/2)+b*Z.of_nat q+c) in *. set (x:=lamT 1) in *. set (K:=KU e 0) in *.
 apply Z.le_trans with (4097*(x^Z.of_nat r*K)*2^m).
 - apply Z.le_trans with (4097*(4^Z.of_nat (h/2)*(2^(b*Z.of_nat q)*x^Z.of_nat r)*K*2^c)).
   + rewrite Eh. apply Z.mul_le_mono_nonneg_l;[(clear;lia)|]. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;(clear; lia)|]. apply Z.mul_le_mono_nonneg_r;[(clear - K K0;lia)|].
     apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;(clear;lia)|]. rewrite <-Eh. subst h. apply blk_up;[(clear - L1 x; lia)|(clear - b0; lia)|exact HB].
   + apply Z.eq_le_incl. unfold m. rewrite four_two by (clear; lia). rewrite !Z.pow_add_r by (first [clear - L1 M P0 b0 c0 m x; nia | clear - c0; nia | nia]). ring.
 - replace (1024*((x-1)*2^36*2^pK e)) with (1024*(x-1)*2^(36+pK e)) by (rewrite Z.pow_add_r by (clear - P0;lia);ring).
   rewrite (two_split (36+pK e) m) by (clear - L1 M b0 c0 m x;lia). replace (1024*(x-1)*(2^(36+pK e-m)*2^m)) with (1024*(x-1)*2^(36+pK e-m)*2^m) by ring. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;(clear;lia)|]. exact Fin.
Qed.
Theorem t_base_gen (h B q r:nat) (b:Z) : h=(B*q+r)%nat -> 0<=b -> 2^b<=(lamT 2-1)^Z.of_nat B ->
 2*Z.of_nat (h/2)+b*Z.of_nat q<=54+pK 9 -> 16*lamT 2*2^(54+pK 9-(2*Z.of_nat (h/2)+b*Z.of_nat q))<=(lamT 2-1)^Z.of_nat r*KL 9 1 -> TA 1<=TB h 1.
Proof.
 intros Eh b0 HB M Fin. unfold lin3xw9_num.TA,lin3xw9_num.TB. change (1+8)%nat with 9%nat. unfold lin3w11_mass.cR. change (36+16*Z.of_nat 1) with 52. change (2*Z.of_nat 1) with 2.
 pose proof (lin3e40_w4.lamT_ge 2) as L2. pose proof (lin3xw9_num.kl_pos' 9 1) as K0. pose proof (Zle_0_nat (lin3e35_kap.P0K 9)) as P0. change (Z.of_nat (lin3e35_kap.P0K 9)) with (pK 9) in P0.
 revert M Fin P0. generalize (pK 9) as p9. intros p9 M Fin P0.
 set (m:=2*Z.of_nat (h/2)+b*Z.of_nat q) in *. set (x:=lamT 2) in *. set (K:=KL 9 1) in *.
 apply Z.le_trans with (16*x*2^(54+p9-m)*2^m).
 - replace (16*x*2^(54+p9-m)*2^m) with (16*x*(2^(54+p9-m)*2^m)) by ring. rewrite <-two_split by (clear - L2 M b0 m x; lia). replace (16*(x*2^52*2^p9)*2^2) with (16*x*(2^52*2^p9*2^2)) by ring. rewrite <-!Z.pow_add_r by (first [clear - P0; lia | clear; lia | lia]).
   apply Z.eq_le_incl. f_equal. f_equal. (clear; lia).
 - apply Z.le_trans with ((x-1)^Z.of_nat r*K*2^m);[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;(clear; lia)|exact Fin]|].
   apply Z.le_trans with (4^Z.of_nat (h/2)*(2^(b*Z.of_nat q)*(x-1)^Z.of_nat r)*K).
   + apply Z.eq_le_incl. unfold m. rewrite (four_two (Z.of_nat (h/2))) by (clear; lia). rewrite Z.pow_add_r by (clear - L2 M P0 b0 m x; nia). ring.
   + apply Z.mul_le_mono_nonneg_r;[(clear - K K0; lia)|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;(clear; lia)|]. rewrite Eh. apply blk_dn;[(clear - L2 x; lia)|(clear - b0; lia)|exact HB].
Qed.

(* ---- the closed facts *)
Lemma cond0 : lin3xw9_num.s_cond 5 48 22. Proof. unfold lin3xw9_num.s_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma cond1 : lin3xw9_num.s_cond 6 206 73. Proof. unfold lin3xw9_num.s_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma cond2 : lin3xw9_num.s_cond 7 837 283. Proof. unfold lin3xw9_num.s_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma cond3 : lin3xw9_num.t_cond 3364. Proof. unfold lin3xw9_num.t_cond. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma lam1_blk : lamT 1^64<=2^9470. Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma lam2_blk : 2^9533<=(lamT 2-1)^16. Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma base0 : SA 5 48 22 0<=SB 5 0.
Proof. apply (s_base_gen 5 48 22 64 0 48 9470);[reflexivity|(clear; lia)|(clear; lia)|exact lam1_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma base1 : SA 6 206 73 0<=SB 6 0.
Proof. apply (s_base_gen 6 206 73 64 3 14 9470);[reflexivity|lia|lia|exact lam1_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma base2 : SA 7 837 283 0<=SB 7 0.
Proof. apply (s_base_gen 7 837 283 64 13 5 9470);[reflexivity|lia|lia|exact lam1_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma base3 : TA 1<=TB 3364 1.
Proof. apply (t_base_gen 3364 16 210 4 9533);[reflexivity|(clear; lia)|exact lam2_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.

(* ---- from the surrogates to the tests *)
Lemma gain_le (l:Z) (h i:nat) : 2<=l -> (i<=h)%nat -> gainAt l h i<=4^Z.of_nat i*l^Z.of_nat h.
Proof.
 intros L I. unfold lin3e555_order.gainAt,muL. replace (Z.of_nat h) with (Z.of_nat i+Z.of_nat (h-i)) by lia. rewrite Z.pow_add_r by lia.
 rewrite Z.mul_assoc,<-Z.pow_mul_l. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. lia.
Qed.
Lemma gain_ge (l:Z) (h i:nat) : 2<=l -> (i<=h)%nat -> 4^Z.of_nat i*(l-1)^Z.of_nat h<=gainAt l h i.
Proof.
 intros L I. unfold lin3e555_order.gainAt,muL. replace (Z.of_nat h) with (Z.of_nat i+Z.of_nat (h-i)) by lia. rewrite Z.pow_add_r by lia.
 rewrite Z.mul_assoc,<-Z.pow_mul_l. apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia|apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia].
Qed.
Theorem safe_of e h c j : 0<=c -> SA e h c j<=SB e j -> lin3w11_rows.safeN (j+e) j h.
Proof.
 intros C0 H. unfold lin3w11_rows.safeN,lin3w11_rows.topN. rewrite lin3w13_rootg.bp_form. unfold lin3xw9_num.SA,lin3xw9_num.SB in H.
 pose proof (lin3e40_w4.lamT_ge (S j)) as L. pose proof (lin3xw9_num.ku_pos (j+e) j) as K0. assert (Z1:1<=2^c) by (apply (Z.pow_le_mono_r 2 0);lia).
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_l;[lia|].
 apply Z.le_trans with (4^Z.of_nat (h/2)*lamT (S j)^Z.of_nat h*KU (j+e) j).
 - apply Z.mul_le_mono_nonneg_r;[lia|]. apply gain_le;[lia|]. apply Nat.div_le_upper_bound;lia.
 - assert (0<=4^Z.of_nat (h/2)*lamT (S j)^Z.of_nat h*KU (j+e) j) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg|];lia). nia.
Qed.
Theorem high_of h j : TA j<=TB h j -> lin3w11_rows.highN (j+8) j h (h/2).
Proof.
 intro H. unfold lin3w11_rows.highN. rewrite lin3w13_rootg.bp_form. unfold lin3xw9_num.TA,lin3xw9_num.TB in H.
 pose proof (lin3e40_w4.lamT_ge (S j)) as L. pose proof (lin3xw9_num.kl_pos' (j+8) j) as K0. assert (Z1:1<=2^(2*Z.of_nat j)) by (apply (Z.pow_le_mono_r 2 0);lia).
 assert (W:0<=16*(lamT (S j)*cR j*2^pK (j+8))) by (unfold lin3w11_mass.cR;repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;unfold lin3e83_law.pK;lia).
 apply Z.le_trans with (16*(lamT (S j)*cR j*2^pK (j+8))*2^(2*Z.of_nat j));[nia|]. refine (Z.le_trans _ _ _ H _).
 apply Z.mul_le_mono_nonneg_r;[lia|]. apply gain_ge;[lia|]. apply Nat.div_le_upper_bound;lia.
Qed.

(* ---- the four top tests, every j *)
Theorem safe_top0 j : lin3w11_rows.safeN (j+5) j 48.
Proof. apply (safe_of 5 48 22);[lia|]. apply lin3xw9_num.s_all;[lia|lia|exact cond0|exact base0]. Qed.
Theorem safe_top1 j : lin3w11_rows.safeN (j+6) j 206.
Proof. apply (safe_of 6 206 73);[lia|]. apply lin3xw9_num.s_all;[lia|lia|exact cond1|exact base1]. Qed.
Theorem safe_top2 j : lin3w11_rows.safeN (j+7) j 837.
Proof. apply (safe_of 7 837 283);[lia|]. apply lin3xw9_num.s_all;[lia|lia|exact cond2|exact base2]. Qed.
Theorem high_top3 j : lin3w11_rows.highN (j+9) (S j) 3364 1682.
Proof. replace (j+9)%nat with (S j+8)%nat by lia. exact (high_of 3364 (S j) (lin3xw9_num.t_all 3364 cond3 base3 (S j) ltac:(lia))). Qed.
End lin3xw9_base.
