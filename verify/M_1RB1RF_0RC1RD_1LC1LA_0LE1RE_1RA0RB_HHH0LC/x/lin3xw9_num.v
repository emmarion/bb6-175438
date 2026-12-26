(* lin3xw9_num (stage lin3xw9): THE FOUR TOP PRICES AS INTEGER INEQUALITIES IN k, PROVED FOR EVERY k BY A FOURTH-POWER INDUCTION.
   The tests are lin3w11_rows.safeN (row under its ceiling up to a date) and highN (row over its toll at a date).  At the top rows
   (depth d = 0, 1, 2: row j = k-5-d at date 48, 206, 837; depth 3: row j = k-8 at date 3364) they read, with l = lamT (S j), p = pK k:
     safeN k j h : 4097 * muL l^(h/2) l^(h-h/2) * KU k j  <=  1024 * (l-1) * 2^(36+16j) * 2^p ,   KU k j = 2^(34j) * prod_{i<=j} lamT i^15 * KHI2 k
     highN k j h : 16 * l * 2^(36+16j) * 2^p  <=  muL l^(h/2) l^(h-h/2) * KL k j ,                 KL k j = (2^24 1022)^j * prod_{i<=j} lamT i^15 * KLO2 k
   with KHI2 k = KH * (87 + 30 4^k), KLO2 k = KLc * (87 + 30 4^k) (KH, KLc k-free integers of 756 bits), 2^p(k+1) = 2^11 (2^p(k))^4.
   So they DO depend on k (through l, p, KU, KL), but going from (k, row j) to (k+1, row j+1) at the SAME date raises both sides to the
   fourth power up to k-free factors: lamT (j+2) <= 16 lamT (j+1)^4, lamT (j+2) - 1 >= 16 (lamT (j+1) - 1)^4, and KU / KL (ku_four, kl_four).
   The surrogates SA <= SB (with a spare factor 2^c) and TA <= TB (spare 2^(2j)) are therefore inherited from one level to the next as soon
   as ONE closed integer inequality holds (s_cond, t_cond), and each holds at its first level (s_base, t_base: 64th / 16th powers of lamT 1,
   lamT 2 against a power of 2, then numbers of a few thousand bits).
     safe_top0 : safeN (j+5) j 48      safe_top1 : safeN (j+6) j 206      safe_top2 : safeN (j+7) j 837      (every j)
     high_top3 : highN (j+9) (S j) 3364 1682   (every j; the proofs are generic in the date h, instantiated at the end)
   No window, no level cap, no test evaluated per level: the induction is in j, the closed checks are five fixed numbers. *)
From L3 Require lin3w11_rows lin3w11_mass lin3h87_block lin3h78_sharp lin3exd_stop lin3exw_seq lin3w13_rootg lin3e83_law lin3e555_order lin3e40_w4.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Local Opaque lamT.
Local Notation KU := lin3w11_mass.KU.
Local Notation KL := lin3w11_mass.KL.
Local Notation cR := lin3w11_mass.cR.
Local Notation KHI2 := lin3h87_block.KHI2.
Local Notation KLO2 := lin3h87_block.KLO2.
Local Notation pK := lin3e83_law.pK.
Local Notation gainAt := lin3e555_order.gainAt.

(* ---- the tower *)
Lemma lam_ge i : 2<=lamT i. Proof. exact (lin3e40_w4.lamT_ge i). Qed.
Lemma lam_S i : lamT (S i)=(lamT i*(4*lamT i-3))^2. Proof. reflexivity. Qed.
Lemma lam_up i : lamT (S i)<=16*lamT i^4.
Proof. rewrite lam_S. pose proof (lam_ge i). set (l:=lamT i). nia. Qed.
Lemma lam_dn i : 16*(lamT i-1)^4<=lamT (S i)-1.
Proof. rewrite lam_S. pose proof (lam_ge i). set (l:=lamT i). assert (0<=40*l^3-87*l^2+64*l-17) by nia. nia. Qed.
Lemma lam_dn15 i : 15*lamT i^4<=lamT (S i).
Proof. rewrite lam_S. pose proof (lin3w11_mass.lam_big i). change (2^20) with 1048576 in H. set (l:=lamT i) in *. nia. Qed.

(* ---- the two k-dependent constants are k-free integers times 87 + 30 4^k *)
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
Lemma klo_pos k : 0<KLO2 k. Proof. rewrite kl_form. pose proof kl_pos. pose proof (four_pos k). nia. Qed.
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
 assert (A:a*(30*x)<=a*(87+30*x)) by nia. assert (B:0<=a*(30*x)) by nia.
 pose proof (Z.pow_le_mono_l _ _ 3 (conj B A)). replace (27000*(x*(x*x))*a^3) with ((a*(30*x))^3) by ring. lia.
Qed.
Lemma klo_cube k : KLO2 k^3<=(117*KLc)^3*2^(6*Z.of_nat k).
Proof.
 rewrite kl_form,<-two_six. pose proof kl_pos. pose proof (four_pos k). set (x:=4^Z.of_nat k) in *. set (a:=KLc) in *.
 assert (A:a*(87+30*x)<=117*a*x) by nia. assert (B:0<=a*(87+30*x)) by nia.
 pose proof (Z.pow_le_mono_l _ _ 3 (conj B A)). replace ((117*a)^3*(x*(x*x))) with ((117*a*x)^3) by ring. lia.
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
   replace (42*Z.of_nat (S j)) with (42*Z.of_nat j+42) by lia. rewrite Z.pow_add_r by lia.
   pose proof (ku_pos k' (S j)). pose proof (ku_pos k j). pose proof (khi_pos k). pose proof (khi_pos k').
   assert (P42:0<2^(42*Z.of_nat j)) by (apply Z.pow_pos_nonneg;lia).
   set (m:=lamT (S j)) in *. set (m':=lamT (S (S j))) in *. set (V:=KU k' (S j)) in *. set (W:=KU k j) in *. set (G:=KHI2 k) in *. set (G':=KHI2 k') in *.
   set (A:=2^(42*Z.of_nat j)) in *. set (T:=lamT 1^15) in *. clearbody m m' V W G G' A T.
   assert (Q:0<=V*G^4*A) by (apply Z.mul_nonneg_nonneg;[|lia];apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   apply Z.le_trans with (2^34*(16*m^4)^15*2^42*(V*G^4*A)).
   + replace (2^34*m'^15*V*G^4*(A*2^42)) with (2^34*2^42*(V*G^4*A)*m'^15) by ring.
     replace (2^34*(16*m^4)^15*2^42*(V*G^4*A)) with (2^34*2^42*(V*G^4*A)*(16*m^4)^15) by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|exact U15].
   + apply Z.le_trans with (2^34*(16*m^4)^15*2^42*(2^34*T*G'*W^4)).
     * apply Z.mul_le_mono_nonneg_l;[|exact IH]. apply Z.mul_nonneg_nonneg;[|lia]. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg. nia.
     * apply Z.eq_le_incl. ring.
Qed.
Definition HL : Z := 2^72*1022^3.
Theorem kl_four k k' j : KL k j^4*(2^24*1022*lamT 1^15)*KLO2 k'*15^(15*Z.of_nat j)<=KL k' (S j)*KLO2 k^4*HL^Z.of_nat j.
Proof.
 induction j as [|j IH].
 - cbn [lin3w11_mass.KL]. change (15*Z.of_nat 0) with 0. change (Z.of_nat 0) with 0. lia.
 - change (KL k' (S (S j))) with (2^24*1022*lamT (S (S j))^15*KL k' (S j)). change (KL k (S j)) with (2^24*1022*lamT (S j)^15*KL k j).
   pose proof (lam_dn15 (S j)) as U. pose proof (lam_ge (S j)) as L.
   assert (U15:(15*lamT (S j)^4)^15<=lamT (S (S j))^15) by (apply Z.pow_le_mono_l;split;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact U]).
   replace (15*Z.of_nat (S j)) with (15*Z.of_nat j+15) by lia. replace (Z.of_nat (S j)) with (Z.of_nat j+1) by lia. rewrite (Z.pow_add_r 15 (15*Z.of_nat j) 15),(Z.pow_add_r HL (Z.of_nat j) 1) by lia.
   pose proof (kl_pos' k' (S j)). pose proof (kl_pos' k j). pose proof (klo_pos k). pose proof (klo_pos k').
   assert (P15:0<15^(15*Z.of_nat j)) by (apply Z.pow_pos_nonneg;lia). assert (PH:0<HL^Z.of_nat j) by (apply Z.pow_pos_nonneg;[vm_compute;reflexivity|lia]).
   assert (T0:0<lamT 1^15) by (apply Z.pow_pos_nonneg;[pose proof (lam_ge 1);lia|lia]).
   set (m:=lamT (S j)) in *. set (m':=lamT (S (S j))) in *. set (V:=KL k' (S j)) in *. set (W:=KL k j) in *. set (G:=KLO2 k) in *. set (G':=KLO2 k') in *.
   set (R:=15^(15*Z.of_nat j)) in *. set (Hj:=HL^Z.of_nat j) in *. set (T:=lamT 1^15) in *. clearbody m m' V W G G' R Hj T.
   assert (M60:0<=m^60) by (apply Z.pow_nonneg;lia).
   apply Z.le_trans with (2^24*1022*15^15*m^60*HL*(W^4*(2^24*1022*T)*G'*R)).
   + apply Z.eq_le_incl. unfold HL. ring.
   + apply Z.le_trans with (2^24*1022*15^15*m^60*HL*(V*G^4*Hj)).
     * apply Z.mul_le_mono_nonneg_l;[|exact IH]. unfold HL. lia.
     * replace (2^24*1022*15^15*m^60*HL*(V*G^4*Hj)) with (2^24*1022*HL*(V*G^4*Hj)*(15*m^4)^15) by ring.
       replace (2^24*1022*m'^15*V*G^4*(Hj*HL^1)) with (2^24*1022*HL*(V*G^4*Hj)*m'^15) by ring.
       apply Z.mul_le_mono_nonneg_l;[|exact U15]. assert (0<=V*G^4*Hj) by (apply Z.mul_nonneg_nonneg;[|lia];apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]). unfold HL. lia.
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
 set (Q:=G^4*A*4097^3*P^3*Z^3). assert (Q0:0<Q) by (unfold Q;repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia).
 apply (Z.mul_le_mono_pos_r _ _ Q Q0).
 assert (I4:(4097*(P*Lh*U*Z))^4<=(1024*((l-1)*C*W))^4) by (apply Z.pow_le_mono_l;split;[repeat apply Z.mul_nonneg_nonneg;lia|exact IH]).
 assert (S1:4097*(P*Lh'*U'*Z)*Q<=4097^4*P^4*Z^4*(F*Lh^4)*(2^34*T*G'*U^4)).
 { replace (4097*(P*Lh'*U'*Z)*Q) with (4097^4*P^4*Z^4*Lh'*(U'*G^4*A)) by (unfold Q;ring).
   apply Z.mul_le_mono_nonneg;[nn|apply Z.mul_le_mono_nonneg_l;[nn|exact H1]|nn|exact H3]. }
 assert (S2:4097^4*P^4*Z^4*(F*Lh^4)*(2^34*T*G'*U^4)<=(4097*(P*Lh*U*Z))^4*(F*2^36*T*G)).
 { replace ((4097*(P*Lh*U*Z))^4*(F*2^36*T*G)) with ((4097^4*P^4*Z^4*F*Lh^4*2^34*T*U^4)*(4*G)) by ring.
   replace (4097^4*P^4*Z^4*(F*Lh^4)*(2^34*T*G'*U^4)) with ((4097^4*P^4*Z^4*F*Lh^4*2^34*T*U^4)*G') by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia|exact H4]. }
 assert (S3:(4097*(P*Lh*U*Z))^4*(F*2^36*T*G)<=(1024*((l-1)*C*W))^4*(F*2^36*T*G)) by (apply Z.mul_le_mono_nonneg_r;[repeat apply Z.mul_nonneg_nonneg;lia|exact I4]).
 assert (S4:(1024*((l-1)*C*W))^4*(F*2^36*T*G)<=(1024*(l-1)^4*W^4*G)*(16*2^27*C*A*G^3*4097^3*P^3*Z^3)).
 { replace ((1024*((l-1)*C*W))^4*(F*2^36*T*G)) with ((1024*(l-1)^4*W^4*G)*(1024^3*C^4*F*2^36*T)) by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia|exact Key]. }
 assert (S5:(1024*(l-1)^4*W^4*G)*(16*2^27*C*A*G^3*4097^3*P^3*Z^3)<=1024*((l'-1)*(2^16*C)*W')*Q).
 { rewrite H5. replace ((1024*(l-1)^4*W^4*G)*(16*2^27*C*A*G^3*4097^3*P^3*Z^3)) with ((1024*2^27*C*W^4*Q)*(16*(l-1)^4)) by (unfold Q;ring).
   replace (1024*((l'-1)*(2^16*C)*(2^11*W^4))*Q) with ((1024*2^27*C*W^4*Q)*(l'-1)) by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia|exact H2]. }
 exact (Z.le_trans _ _ _ S1 (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 (Z.le_trans _ _ _ S4 S5)))).
Qed.
Lemma t_step_alg (l l' Mh Mh' V V' G G' c1 R Hj W W' C P E F:Z) :
 2<=l -> 0<=Mh -> 0<=V -> 0<=V' -> 0<G -> 0<=G' -> 0<=c1 -> 0<=R -> 0<Hj -> 0<W -> 0<C -> 0<P -> 0<E -> 0<=F ->
 16*(l*C*W)*E<=P*Mh*V -> l'<=16*l^4 -> F*Mh^4<=Mh' -> V^4*c1*G'*R<=V'*G^4*Hj -> G<=G' -> W'=2^11*W^4 ->
 2^37*Hj*G^3*P^3<=F*c1*R*2^16*C^3*E^3 ->
 16*(l'*(2^16*C)*W')*(4*E)<=P*Mh'*V'.
Proof.
 intros l2 m0 v0 v0' g0 g0' c0 r0 h0 w0 cc0 p0 e0 f0 IH H1 H2 H3 H4 H5 Key.
 set (Q:=G^4*Hj*P^3). assert (Q0:0<Q) by (unfold Q;repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia).
 apply (Z.mul_le_mono_pos_r _ _ Q Q0).
 assert (I4:(16*(l*C*W)*E)^4<=(P*Mh*V)^4) by (apply Z.pow_le_mono_l;split;[repeat apply Z.mul_nonneg_nonneg;lia|exact IH]).
 assert (S1:16*(l'*(2^16*C)*W')*(4*E)*Q<=(2^37*C*E*W^4*Q)*l^4).
 { rewrite H5. replace (16*(l'*(2^16*C)*(2^11*W^4))*(4*E)*Q) with ((2^33*C*E*W^4*Q)*l') by ring.
   replace ((2^37*C*E*W^4*Q)*l^4) with ((2^33*C*E*W^4*Q)*(16*l^4)) by ring.
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia|exact H1]. }
 assert (S2:(2^37*C*E*W^4*Q)*l^4<=(F*c1*R*2^16*C^3*E^3)*(C*E*W^4*G')*l^4).
 { replace ((2^37*C*E*W^4*Q)*l^4) with ((C*E*W^4*l^4)*(2^37*Hj*G^3*P^3)*G) by (unfold Q;ring).
   replace ((F*c1*R*2^16*C^3*E^3)*(C*E*W^4*G')*l^4) with ((C*E*W^4*l^4)*(F*c1*R*2^16*C^3*E^3)*G') by ring.
   apply Z.mul_le_mono_nonneg;[nn|apply Z.mul_le_mono_nonneg_l;[nn|exact Key]|lia|exact H4]. }
 assert (S3:(F*c1*R*2^16*C^3*E^3)*(C*E*W^4*G')*l^4=(F*c1*G'*R)*(16*(l*C*W)*E)^4) by ring.
 assert (S4:(F*c1*G'*R)*(16*(l*C*W)*E)^4<=(F*c1*G'*R)*(P*Mh*V)^4).
 { apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;lia|exact I4]. }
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
(* the closed conditions (k-free): one per depth, and one for depth 3 *)
Definition s_cond (e h:nat) (c:Z) : Prop :=
 2^143*(2^Z.of_nat h)^4*lamT 1^15<=(2^c)^3*(2^Z.of_nat (h/2))^6*(2^Z.of_nat e)^6*27000*KH^3*4097^3.
Definition t_cond (h:nat) : Prop := 2^85*(117*KLc)^3*(4^Z.of_nat (h/2))^3<=(2^Z.of_nat h)^4*(2^24*1022*lamT 1^15)*2^124.

Lemma cR_S j : cR (S j)=2^16*cR j.
Proof. unfold lin3w11_mass.cR. rewrite Nat2Z.inj_succ,<-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma cR_form j : cR j=2^36*(2^Z.of_nat j)^16.
Proof. unfold lin3w11_mass.cR. rewrite Z.pow_add_r,<-Z.pow_mul_r by lia. f_equal. f_equal. lia. Qed.
Lemma two_mul (a b:nat) : 2^Z.of_nat (a*b)=(2^Z.of_nat a)^Z.of_nat b. Proof. rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. reflexivity. Qed.
Lemma four_half (i:nat) : 4^Z.of_nat i=(2^Z.of_nat i)^2.
Proof. rewrite <-Z.pow_mul_r by lia. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma pow_up (l l':Z) (h:nat) : 0<=l' -> 0<=l -> l'<=16*l^4 -> l'^Z.of_nat h<=(2^Z.of_nat h)^4*(l^Z.of_nat h)^4.
Proof.
 intros A B C. apply Z.le_trans with ((16*l^4)^Z.of_nat h);[apply Z.pow_le_mono_l;lia|].
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia. change 16 with (2^4). rewrite <-!Z.pow_mul_r by lia.
 replace (4*Z.of_nat h) with (Z.of_nat h*4) by lia. lia.
Qed.
Lemma pow_dn (l l':Z) (h:nat) : 2<=l -> 16*(l-1)^4<=l'-1 -> (2^Z.of_nat h)^4*((l-1)^Z.of_nat h)^4<=(l'-1)^Z.of_nat h.
Proof.
 intros A C. apply Z.le_trans with ((16*(l-1)^4)^Z.of_nat h);[|apply Z.pow_le_mono_l;split;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact C]].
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
   apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia|exact G3].
Qed.
Lemma t_key (X Hj G c1 C E P F K0 n:Z) : 0<X -> 0<=Hj -> 0<=G -> 0<=c1 -> 0<=P -> 0<=K0 -> C=2^36*X^16 -> E=X^2 ->
 Hj<=X^48*15^(15*n) -> G^3<=K0^3*(X^6*2^48) -> 2^85*K0^3*P^3<=F*c1*2^124 -> 0<=n ->
 2^37*Hj*G^3*P^3<=F*c1*15^(15*n)*2^16*C^3*E^3.
Proof.
 intros x0 h0 g0 c0 p0 k0 EC EE HY G3 Cd N. subst C E. assert (y0:0<=15^(15*n)) by (apply Z.pow_nonneg;lia). set (Y:=15^(15*n)) in *.
 apply Z.le_trans with (2^37*(X^48*Y)*(K0^3*(X^6*2^48))*P^3).
 - apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.mul_le_mono_nonneg;[lia|apply Z.mul_le_mono_nonneg_l;[lia|exact HY]|apply Z.pow_nonneg;lia|exact G3].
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
   + apply Z.pow_pos_nonneg;lia.
   + apply Z.pow_nonneg;lia.
   + apply Z.lt_le_incl,khi_pos.
   + apply Z.pow_nonneg;lia.
   + apply Z.pow_nonneg;lia.
   + apply Z.pow_nonneg;lia.
   + apply Z.pow_nonneg;lia.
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
