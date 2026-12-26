From L3 Require lin3e573_order lin3e549_second lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e555_order lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3e27_geo.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e38_lvl lin3w11_mass lin3exv_law lin3exv_rows.
Local Open Scope Z_scope.
Local Opaque lamT.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xt8_lead (stage LINKS).  ONE NUMBER PER LEVEL FOR ALL ROWS, level k and row index j variables.
   Row j (j = 0 is row two) has growth l_j = lamT (S j), scale X_j = XL k j = 4^PL k (S (S j)), mass massR k j.
   massL = the mass with each factor Gr replaced by its leading term Hl; massR is within the product of (1 - 1/(64 X_i)) below it (mass_lead).
     rho_step   : massL_(j+1) / ((l_(j+1)-1) X_(j+1)) = stepR l_j * massL_j / ((l_j-1) X_j)     EXACT, the multiplier does not depend on k
     lead_closed: massL_j / ((l_j-1) X_j) = piR j * basePrice k / ((lamT 1-1) X_0)          EXACT: every row is row two's number times a k-free integer
     rows_follow_root, lead_vertical, lead_diagonal: consequences for two levels.
     value_closed: the value of row j at ANY date and marker, against its own scale, in terms of basePrice k / ((lamT 1-1) X_0), the gain and piR j. *)
Local Notation basePrice := lin3e549_second.basePrice.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Definition XL (k j:nat) : Z := 4^Z.of_nat (PL k (S (S j))).
Definition Hl (l X:Z) : Z := (mm l*mm l-1)*((mm l-1)*(262144*X^3)).
Fixpoint massL (k j:nat) : Z := match j with
 | O => basePrice k
 | S i => mm (lamT (S i))^3*(Sp (lamT (S i))*(Hl (lamT (S i)) (XL k i)*massL k i)) end.
Definition stepR (l:Z) : Z := 4*mm l^3*((mm l*mm l-1)*(mm l-1)).
Fixpoint piR (j:nat) : Z := match j with O => 1 | S i => stepR (lamT (S i))*piR i end.
Definition topA (k j:nat) : Z := (lamT (S j)-1)*XL k j.
Fixpoint dnL (k j:nat) : Z := match j with O => 1 | S i => 64*XL k i*dnL k i end.
Fixpoint dfL (k j:nat) : Z := match j with O => 1 | S i => (64*XL k i-1)*dfL k i end.

Lemma XL_S k j : XL k (S j)=65536*XL k j^4.
Proof. unfold XL. exact (size_S k (S (S j))). Qed.
Lemma pow4_ge y : 1<=y -> y<=y^4.
Proof. intro Y. assert (A:1<=y*y) by nia. assert (B:1<=y*(y*y)) by nia. assert (C:y*1<=y*(y*(y*y))) by (apply Z.mul_le_mono_nonneg_l;lia). replace (y^4) with (y*(y*(y*y))) by ring. lia. Qed.
Lemma XL_pos k j : 0<XL k j. Proof. unfold XL. apply Z.pow_pos_nonneg;lia. Qed.
Lemma lam_ge2 i : 2<=lamT i. Proof. exact (lin3e40_w4.lamT_ge i). Qed.
Lemma topA_pos k j : 0<topA k j. Proof. unfold topA. pose proof (lam_ge2 (S j)). pose proof (XL_pos k j). nia. Qed.
Lemma sp_m l : Sp l*(l-1)=mm l*mm l-1. Proof. exact (sp_unit l). Qed.

Theorem rho_step k j : massL k (S j)*topA k j=stepR (lamT (S j))*massL k j*topA k (S j).
Proof.
 unfold topA. cbn [massL]. rewrite XL_S,(lam_S (S j)). unfold Hl,stepR.
 set (l:=lamT (S j)). set (X:=XL k j). set (M:=massL k j). pose proof (sp_m l) as E. set (m:=mm l) in *. set (s:=Sp l) in *. clearbody l X M m s.
 transitivity (m^3*(s*(l-1))*((m*m-1)*((m-1)*(262144*X^3)))*M*X);[ring|]. rewrite E. ring.
Qed.
Theorem lead_closed k j : massL k j*topA k 0=basePrice k*piR j*topA k j.
Proof.
 induction j as [|j IH];[cbn [massL piR];ring|].
 apply (Z.mul_reg_r _ _ (topA k j));[pose proof (topA_pos k j);lia|].
 transitivity (massL k (S j)*topA k j*topA k 0);[ring|]. rewrite rho_step.
 transitivity (stepR (lamT (S j))*topA k (S j)*(massL k j*topA k 0));[ring|]. rewrite IH. cbn [piR]. ring.
Qed.
(* the normalised lead mass of row j, divided by that of row two, is piR j at EVERY level: rows carry no number of their own *)
Theorem rows_follow_root k k' j :
 massL k j*topA k 0*(basePrice k'*topA k' j)=massL k' j*topA k' 0*(basePrice k*topA k j).
Proof. rewrite !lead_closed. ring. Qed.
(* level to level, same row: the ratio goes to its fourth power times row two's step, divided by piR j^3 (cf. lin3exw_seq.root_step) *)
Theorem lead_vertical k k' j :
 massL k' j*topA k j^4*topA k' 0*basePrice k^4*piR j^3=massL k j^4*topA k' j*topA k 0^4*basePrice k'.
Proof.
 transitivity (massL k' j*topA k' 0*topA k j^4*basePrice k^4*piR j^3);[ring|]. rewrite lead_closed.
 transitivity (topA k' j*basePrice k'*(massL k j*topA k 0)^4);[|ring]. rewrite lead_closed. ring.
Qed.
(* diagonal: row j+1 at level k' against row j at level k *)
Theorem lead_diagonal k k' j :
 massL k' (S j)*topA k j^4*topA k' 0*basePrice k^4*piR j^3=stepR (lamT (S j))*massL k j^4*topA k' (S j)*topA k 0^4*basePrice k'.
Proof.
 transitivity (massL k' (S j)*topA k' 0*topA k j^4*basePrice k^4*piR j^3);[ring|]. rewrite lead_closed.
 transitivity (topA k' (S j)*basePrice k'*stepR (lamT (S j))*(massL k j*topA k 0)^4);[|ring]. rewrite lead_closed. cbn [piR]. ring.
Qed.

(* ---- the true masses against the lead *)
Lemma mm_le_X k j : (7<=k)%nat -> mm (lamT (S j))<=XL k j.
Proof.
 intro K. pose proof (mm_small k (S j) K) as M. unfold XL. rewrite (size_S k (S j)).
 assert (P:1<=4^Z.of_nat (PL k (S j))) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=4^Z.of_nat (PL k (S j))) in *. clearbody y.
 pose proof (pow4_ge y P). lia.
Qed.
Lemma gr_bounds k j : (7<=k)%nat -> let l:=lamT (S j) in let X:=XL k j in
 Gr l X<=Hl l X /\ (64*X-1)*Hl l X<=64*X*Gr l X.
Proof.
 intros K l X. pose proof (lam_big (S j)) as L. pose proof (mm_le_X k j K) as MX. fold l X in L,MX. split.
 - exact (gr_up l X L MX).
 - pose proof (gr_low l X 0 0 0 0 L MX ltac:(ring)) as G. unfold Hl.
   assert (E:(64*X-1)*((mm l*mm l-1)*((mm l-1)*(262144*X^3)))=64*X*((mm l*mm l-1)*((mm l-1)*(262144*X^3-4096*X^2)))) by ring.
   rewrite E. assert (0<X) by (unfold X;apply XL_pos). apply Z.mul_le_mono_nonneg_l;[lia|exact G].
Qed.
Lemma sp_pos l : 2<=l -> 0<Sp l. Proof. intro L. unfold Sp,mm,muL. nia. Qed.
Theorem mass_lead k j : (7<=k)%nat -> 0<massR k j<=massL k j /\ massL k j*dfL k j<=massR k j*dnL k j.
Proof.
 intro K. induction j as [|j IH].
 - cbn [massR massL dfL dnL]. pose proof (massR_pos k 0 ltac:(lia)) as P. cbn [massR] in P. lia.
 - destruct IH as ((P & U) & D). pose proof (massR_pos k (S j) ltac:(lia)) as P'. destruct (gr_bounds k j K) as (G1 & G2).
   cbn [massR massL dfL dnL] in *. rewrite child_form in *. change (4^Z.of_nat (PL k (S (S j)))) with (XL k j) in *.
   set (l:=lamT (S j)) in *. set (X:=XL k j) in *. pose proof (XL_pos k j) as X0. fold X in X0. pose proof (sp_pos l (lam_ge2 _)) as S0.
   assert (M0:0<mm l) by (assert (2<=l) by apply lam_ge2;unfold mm,muL;nia). assert (M3:0<mm l^3) by (apply Z.pow_pos_nonneg;lia).
   set (a:=mm l^3) in *. set (s:=Sp l) in *. set (g:=Gr l X) in *. set (h:=Hl l X) in *. set (R:=massR k j) in *. set (L:=massL k j) in *.
   assert (dfp:0<=dfL k j). { clear. induction j as [|j IH];cbn [dfL];[lia|]. pose proof (XL_pos k j). nia. }
   assert (dnp:0<=dnL k j). { clear. induction j as [|j IH];cbn [dnL];[lia|]. pose proof (XL_pos k j). nia. }
   set (f:=dfL k j) in *. set (n:=dnL k j) in *. clearbody a s g h R L f n l X.
   assert (Q1:0<s*g*R) by exact (proj1 (Z.mul_pos_cancel_l a (s*g*R) M3) P').
   assert (Q2:0<g*R) by (rewrite <-Z.mul_assoc in Q1;exact (proj1 (Z.mul_pos_cancel_l s (g*R) S0) Q1)).
   assert (g0:0<g) by exact (proj1 (Z.mul_pos_cancel_r g R P) Q2). assert (h0:0<h) by lia.
   split;[split;[lia|]|].
   + assert (B:s*g*R<=s*(h*L)) by (replace (s*(h*L)) with (s*h*L) by ring;apply Z.mul_le_mono_nonneg;nia). nia.
   + (* a s h L (64X-1) f <= a s (64X g) L f <= a s (64X g) R n *)
     assert (B1:(64*X-1)*h*(L*f)<=64*X*g*(L*f)) by (apply Z.mul_le_mono_nonneg_r;[nia|lia]).
     assert (B2:64*X*g*(L*f)<=64*X*g*(R*n)) by (apply Z.mul_le_mono_nonneg_l;[nia|lia]).
     replace (a*(s*(h*L))*((64*X-1)*f)) with (a*s*((64*X-1)*h*(L*f))) by ring.
     replace (a*(s*g*R)*(64*X*n)) with (a*s*(64*X*g*(R*n))) by ring.
     apply Z.mul_le_mono_nonneg_l;[nia|lia].
Qed.
(* ---- the closed form of every row test.  value x of row j at date u, marker i (i <= u):
     (l_j-1) x + kap = gain * massR ;  so  ((l_j-1) x + kap) * topA k 0  lies in  [gain * basePrice * piR j * topA k j * dfL/dnL , gain * basePrice * piR j * topA k j] *)
Theorem value_closed k j d r u i : (7<=k)%nat -> lin3w11_rows.isRow k j d r -> (i<=u)%nat ->
 let V:=(lamT (S j)-1)*valueAt d r u i+kapT k (S j) in let G:=gainAt (lamT (S j)) u i*basePrice k*piR j*topA k j in
 V*topA k 0<=G /\ G*dfL k j<=V*topA k 0*dnL k j.
Proof.
 intros K R I V G. pose proof (row_mass_at k j d r u i R I) as E. fold V in E. destruct (mass_lead k j K) as ((P & U) & D).
 pose proof (lead_closed k j) as C. pose proof (topA_pos k 0) as T0. pose proof (lin3w11_rows.gain_nn (lamT (S j)) u i (lam_ge2 _)) as g0.
 assert (G1:G=gainAt (lamT (S j)) u i*(massL k j*topA k 0)) by (unfold G;rewrite C;ring).
 rewrite G1,E. set (g:=gainAt (lamT (S j)) u i) in *. clearbody g. split.
 - replace (g*massR k j*topA k 0) with (topA k 0*(g*massR k j)) by ring. replace (g*(massL k j*topA k 0)) with (topA k 0*(g*massL k j)) by ring.
   apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;lia.
 - replace (g*(massL k j*topA k 0)*dfL k j) with (g*topA k 0*(massL k j*dfL k j)) by ring.
   replace (g*massR k j*topA k 0*dnL k j) with (g*topA k 0*(massR k j*dnL k j)) by ring.
   apply Z.mul_le_mono_nonneg_l;[nia|exact D].
Qed.
(* the defect is tiny: dnL - dfL <= dnL / (32 X_0) (each X_i >= X_0, and X_0 >= 4^976) *)
Lemma defect_small k j : 0<=dnL k j-dfL k j /\ (dnL k j-dfL k j)*(64*XL k 0)<=dnL k j*Z.of_nat j.
Proof.
 assert (Mono:forall i,XL k 0<=XL k i).
 { induction i as [|i IH];[lia|]. rewrite XL_S. pose proof (XL_pos k i). pose proof (pow4_ge (XL k i) ltac:(lia)). lia. }
 induction j as [|j IH];[cbn;lia|]. cbn [dnL dfL]. destruct IH as (A & B). pose proof (XL_pos k j) as X0. pose proof (Mono j) as Mj. pose proof (XL_pos k 0) as Z0.
 assert (np:0<=dnL k j). { clear - k. induction j as [|j IH];cbn [dnL];[lia|]. pose proof (XL_pos k j). nia. }
 assert (fp:0<=dfL k j). { clear - k. induction j as [|j IH];cbn [dfL];[lia|]. pose proof (XL_pos k j). nia. }
 set (X:=XL k j) in *. set (Z0':=XL k 0) in *. set (n:=dnL k j) in *. set (f:=dfL k j) in *. clearbody X Z0' n f.
 split;[nia|].
 replace ((64*X*n-(64*X-1)*f)*(64*Z0')) with (64*X*((n-f)*(64*Z0'))+f*(64*Z0')) by ring.
 assert (C1:64*X*((n-f)*(64*Z0'))<=64*X*(n*Z.of_nat j)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact B]).
 assert (C2:f*(64*Z0')<=n*(64*X)) by (apply Z.mul_le_mono_nonneg;lia).
 rewrite Nat2Z.inj_succ. nia.
Qed.
(* sizes: the size of row i at level k+1 is that of row i+1 at level k plus a k-free amount *)
Theorem size_diag k i : (1<=k)%nat -> (N.of_nat (PL (S k) i)+8*Lm i=N.of_nat (PL k (S i))+8*Lm (S i))%N.
Proof. intro K. rewrite (PL_fam (S k) i ltac:(lia)),(PL_fam k (S i) K). do 2 f_equal. f_equal. lia. Qed.
