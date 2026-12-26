From L3 Require lin3e302_pure lin3e302_slope lin3e566_weight lin3h78_sharp.
From Coq Require Import ZArith Lia.
From L3 Require Import lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exv_law (worker FOUR).  THE RECURSION OF THE ROWS AS ONE FACTORED IDENTITY, on numbers only.
     l = growth of a row, m = l (4l-3) (so the next row's growth is m^2), X = 4^P of the row, V = (l-1) x + kap the mass of a value x.
   child_form: the next row's start mass is  m^3 * Sp l * Gr l X * V.  From it, for the value x of a row at (date 4t, marker 2t) and the value x' of the NEXT row at (date t-3, marker 0):
     m^3 * V' = Sp l * Gr l X * V       (exact, `four_exact` in lin3exv_rows)
   and the bounds below say that x'/X' is 4 x/X up to the factor (m-1)(m^2-1)/m^3 = (1-1/m)^2 (1+1/m) and terms of size X^(1/4)/X. *)
Definition mm (l:Z) : Z := l*muL l.
Definition Sp (l:Z) : Z := (4*l+1)*(mm l+1).
Definition Gr (l X:Z) : Z := (mm l*mm l-1)*((mm l-1)*(262144*X^3)-2048*(4*l+1)*X^2-128*X)+(mm l+4*l+1+4*l*mm l).
Lemma next_square l : lamNext l=mm l*mm l. Proof. unfold lamNext,mm. ring. Qed.
Lemma sp_unit l : Sp l*(l-1)=mm l*mm l-1. Proof. unfold Sp,mm,muL. ring. Qed.
Lemma four_unit l : (4*l+1)*(l-1)=mm l-1. Proof. unfold mm,muL. ring. Qed.
Lemma factor_form P l : lin3e302_pure.factor P l=Sp l*(muL l^2*Gr l (4^Z.of_nat P)).
Proof.
 unfold lin3e302_pure.factor,lin3e302_pure.multiplier.
 assert (E:4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P*4^Z.of_nat P)).
 { replace (Z.of_nat (2*P+5)) with (Z.of_nat P+Z.of_nat P+5) by lia. rewrite !Z.pow_add_r by lia. change (4^5) with 1024. ring. }
 rewrite E,lin3h78_sharp.slope_cubic. unfold lin3h78_sharp.C3,lin3h78_sharp.C2n,lin3h78_sharp.C1n,lin3h78_sharp.C0,lin3e302_slope.spread,Sp,Gr.
 rewrite next_square. unfold mm. ring.
Qed.
Theorem child_form P l V : lin3e566_weight.childWeight P l V=mm l^3*(Sp l*Gr l (4^Z.of_nat P)*V).
Proof. unfold lin3e566_weight.childWeight. rewrite factor_form. unfold mm. ring. Qed.
Lemma mm_big l : 2^20<=l -> 2^41<=mm l /\ 3*(l*l)<=mm l<=4*(l*l) /\ 1024*(4*l)<=mm l.
Proof. intro L. change (2^20) with 1048576 in L. change (2^41) with 2199023255552. unfold mm,muL. nia. Qed.
Section Link.
Variables l X E x kp x' kp' E' : Z.
Local Notation m := (mm l).
Hypothesis L : 2^20<=l.
Hypothesis X1 : m<=X.
Hypothesis Kp : 0<=kp<=(l-1)*E.
Hypothesis Kn : 0<=kp'<=(m*m-1)*E'.
Hypothesis Vp : 0<=(l-1)*x+kp.
Hypothesis Law : m^3*((m*m-1)*x'+kp')=Sp l*Gr l X*((l-1)*x+kp).
Lemma m2 : 2<=m. Proof. pose proof (proj1 (mm_big l L)). change (2^41) with 2199023255552 in H. lia. Qed.
Lemma n0 : 0<m*m-1. Proof. pose proof m2. nia. Qed.
Lemma sp0 : 0<Sp l. Proof. pose proof m2. unfold Sp. change (2^20) with 1048576 in L. nia. Qed.
Lemma xe_nn : 0<=x+E.
Proof. change (2^20) with 1048576 in L. assert (H:0<=(l-1)*(x+E)) by lia. clear - H L. nia. Qed.
Lemma gr_up : Gr l X<=(m*m-1)*((m-1)*(262144*X^3)).
Proof.
 pose proof m2 as M. pose proof (mm_big l L) as (_ & _ & B). change (2^20) with 1048576 in L. unfold Gr.
 assert (H:m+4*l+1+4*l*m<=(m*m-1)*(2048*(4*l+1)*X^2)).
 { assert (A:1*1<=X^2) by (replace (X^2) with (X*X) by ring;apply Z.mul_le_mono_nonneg;lia).
   apply Z.le_trans with ((m*m-1)*(2048*(4*l+1)*1)).
   - assert (m*m-1>=m) by nia. nia.
   - apply Z.mul_le_mono_nonneg_l;[nia|]. apply Z.mul_le_mono_nonneg_l;lia. }
 pose proof n0. assert (0<=(m*m-1)*(128*X)) by (apply Z.mul_nonneg_nonneg;lia).
 rewrite !Z.mul_sub_distr_l. lia.
Qed.
Lemma gr_low : (m*m-1)*((m-1)*(262144*X^3-4096*X^2))<=Gr l X.
Proof.
 pose proof m2 as M. pose proof (mm_big l L) as (_ & _ & B). pose proof (four_unit l) as F. pose proof n0 as N0. change (2^20) with 1048576 in L. unfold Gr.
 assert (H:2048*(4*l+1)*X^2+128*X<=(m-1)*(4096*X^2)).
 { rewrite <-F. replace (X^2) with (X*X) by ring. assert (A:1*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (0<=X*X) by lia. replace ((4*l+1)*(l-1)*(4096*(X*X))) with ((4*l+1)*(X*X)*(4096*(l-1))) by ring.
   replace (2048*(4*l+1)*(X*X)) with ((4*l+1)*(X*X)*2048) by ring. assert (Q:128*X<=(4*l+1)*(X*X)*128) by nia.
   apply Z.le_trans with ((4*l+1)*(X*X)*2176);[lia|]. apply Z.mul_le_mono_nonneg_l;[nia|lia]. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (m*m-1) ltac:(lia) H) as H2.
 assert (0<=4*l*m) by nia. rewrite !Z.mul_sub_distr_l,!Z.mul_add_distr_l in *. lia.
Qed.
(* THE UPPER BOUND: x' <= 2^18 X^3 (m-1)(m^2-1)/m^3 (x+E) *)
Theorem four_up : m^3*x'<=(m-1)*(m*m-1)*(262144*X^3)*(x+E).
Proof.
 pose proof m2 as M. pose proof n0 as N0. pose proof sp0 as S0. pose proof gr_up as G. pose proof (sp_unit l) as U. change (2^20) with 1048576 in L.
 assert (X3:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 set (Y:=262144*X^3) in *. clearbody Y.
 pose proof Vp as V0.
 assert (Vu:(l-1)*x+kp<=(l-1)*(x+E)) by lia.
 assert (A:Sp l*Gr l X*((l-1)*x+kp)<=Sp l*((m*m-1)*((m-1)*Y))*((l-1)*(x+E))).
 { apply Z.le_trans with (Sp l*((m*m-1)*((m-1)*Y))*((l-1)*x+kp)).
   - apply Z.mul_le_mono_nonneg_r;[exact V0|]. apply Z.mul_le_mono_nonneg_l;lia.
   - apply Z.mul_le_mono_nonneg_l;[|exact Vu]. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.mul_nonneg_nonneg;lia. }
 replace (Sp l*((m*m-1)*((m-1)*Y))*((l-1)*(x+E))) with (Sp l*(l-1)*((m*m-1)*((m-1)*Y)*(x+E))) in A by ring. rewrite U in A.
 rewrite <-Law in A. assert (P3:0<=m^3) by (apply Z.pow_nonneg;lia).
 assert (B:(m*m-1)*(m^3*x')<=(m*m-1)*((m-1)*(m*m-1)*Y*(x+E))).
 { apply Z.le_trans with (m^3*((m*m-1)*x'+kp')).
   - assert (0<=m^3*kp') by (apply Z.mul_nonneg_nonneg;lia). replace (m^3*((m*m-1)*x'+kp')) with ((m*m-1)*(m^3*x')+m^3*kp') by ring. lia.
   - refine (Z.le_trans _ _ _ A _). apply Z.eq_le_incl. ring. }
 apply Z.mul_le_mono_pos_l in B;[exact B|exact N0].
Qed.
Lemma next_nn : 0<=x'+E'.
Proof.
 pose proof m2 as M. pose proof n0 as N0. pose proof sp0 as S0. pose proof gr_low as G. assert (P3:0<m^3) by (apply Z.pow_pos_nonneg;lia).
 assert (Y0:0<=262144*X^3-4096*X^2) by (replace (262144*X^3-4096*X^2) with (4096*(X*X)*(64*X-1)) by ring;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]|lia]).
 assert (G0:0<=Gr l X) by (refine (Z.le_trans _ _ _ _ G);apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
 assert (A:0<=m^3*((m*m-1)*x'+kp')) by (rewrite Law;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Vp]).
 assert (B:0<=(m*m-1)*x'+kp') by nia. assert (C:0<=(m*m-1)*(x'+E')) by lia. nia.
Qed.
(* THE LOWER BOUND, same constant *)
Theorem four_low : (m-1)*(m*m-1)*(262144*X^3-4096*X^2)*x<=m^3*(x'+E').
Proof.
 pose proof m2 as M. pose proof n0 as N0. pose proof sp0 as S0. pose proof gr_low as G. pose proof (sp_unit l) as U. change (2^20) with 1048576 in L.
 assert (Y0:0<=262144*X^3-4096*X^2) by (replace (262144*X^3-4096*X^2) with (4096*(X*X)*(64*X-1)) by ring;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]|lia]).
 destruct (Z.lt_ge_cases x 0) as [Neg|Xp].
 { pose proof next_nn as Nn. assert (P3:0<=m^3) by (apply Z.pow_nonneg;lia). apply Z.le_trans with 0;[|apply Z.mul_nonneg_nonneg;assumption].
   assert (0<=(m-1)*(m*m-1)*(262144*X^3-4096*X^2)) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Y0]). apply Z.mul_nonneg_nonpos;[assumption|lia]. }
 set (Y:=262144*X^3-4096*X^2) in *. clearbody Y.
 assert (G0:0<=(m*m-1)*((m-1)*Y)) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
 assert (A:Sp l*((m*m-1)*((m-1)*Y))*((l-1)*x)<=Sp l*Gr l X*((l-1)*x+kp)).
 { apply Z.le_trans with (Sp l*Gr l X*((l-1)*x)).
   - apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|]. apply Z.mul_le_mono_nonneg_l;lia.
   - apply Z.mul_le_mono_nonneg_l;[|lia]. apply Z.mul_nonneg_nonneg;lia. }
 replace (Sp l*((m*m-1)*((m-1)*Y))*((l-1)*x)) with (Sp l*(l-1)*((m*m-1)*((m-1)*Y)*x)) in A by ring. rewrite U,<-Law in A.
 assert (P3:0<=m^3) by (apply Z.pow_nonneg;lia).
 assert (B:(m*m-1)*((m-1)*(m*m-1)*Y*x)<=(m*m-1)*(m^3*(x'+E'))).
 { refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ A _)).
   - ring.
   - replace ((m*m-1)*(m^3*(x'+E'))) with (m^3*((m*m-1)*x'+(m*m-1)*E')) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 apply Z.mul_le_mono_pos_l in B;[exact B|exact N0].
Qed.
(* cleaner forms.  X' = 65536 X^4 is the next row's 4^P, so 262144 X^3 = 4 X'/X *)
Theorem four_most : 0<=E -> x'<=262144*X^3*(x+E).
Proof.
 intro E0. pose proof xe_nn as XE. pose proof four_up as H. pose proof m2 as M. assert (P3:0<m^3) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:0<=262144*X^3*(x+E)) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (m^3) P3)). refine (Z.le_trans _ _ _ H _).
 replace ((m-1)*(m*m-1)*(262144*X^3)*(x+E)) with ((m-1)*(m*m-1)*(262144*X^3*(x+E))) by ring.
 apply Z.mul_le_mono_nonneg_r;[exact Y|]. replace (m^3) with (m*(m*m)) by ring. nia.
Qed.
Theorem four_least : (m-2)*(262144*X^3)*x<=m*(x'+E').
Proof.
 pose proof four_low as H. pose proof m2 as M. pose proof (proj1 (mm_big l L)) as MB. change (2^41) with 2199023255552 in MB.
 destruct (Z.lt_ge_cases x 0) as [Neg|Xp].
 { pose proof next_nn as Nn. apply Z.le_trans with 0;[|apply Z.mul_nonneg_nonneg;lia].
   apply Z.mul_nonneg_nonpos;[apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]]|lia]. }
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (m*m) ltac:(nia))).
 replace (m*m*(m*(x'+E'))) with (m^3*(x'+E')) by ring. refine (Z.le_trans _ _ _ _ H).
 replace (m*m*((m-2)*(262144*X^3)*x)) with (4096*(X*X)*x*(64*X*(m*m*(m-2)))) by ring.
 replace ((m-1)*(m*m-1)*(262144*X^3-4096*X^2)*x) with (4096*(X*X)*x*((64*X-1)*((m-1)*(m*m-1)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[|exact Xp];apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]|].
 (* (64X-1)(m^3-m^2-m+1) - 64X(m^3-2m^2) = 64X(m^2-m+1) - (m^3-m^2-m+1) >= 0 since X >= m *)
 assert (A:m*(m*m-m+1)<=64*X*(m*m-m+1)) by (apply Z.mul_le_mono_nonneg_r;nia). lia.
Qed.
(* THE EDGE AT TWO.  AP' = 8 X' - 3 P' - 12 with X' = 65536 X^4; a is the 3 P' + 12 *)
Theorem saved_two a : 0<=E -> a<=262144*X^3 -> x+E<2*X -> x'<=8*(65536*X^4)-a.
Proof.
 intros E0 A H. pose proof (four_most E0) as U. pose proof m2 as M. assert (Y:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 assert (B:262144*X^3*(x+E)<=262144*X^3*(2*X-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (8*(65536*X^4)) with (262144*X^3*(2*X)) by ring. lia.
Qed.
Theorem gone_two : E'<=65*X -> 2*m*X<(m-2)*x -> 8*(65536*X^4)<x'.
Proof.
 intros Ee H. pose proof four_least as U. pose proof m2 as M. pose proof (proj1 (mm_big l L)) as MB. change (2^41) with 2199023255552 in MB.
 assert (Y:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 assert (B:262144*X^3*(2*m*X+1)<=262144*X^3*((m-2)*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C:m*E'<262144*X^3).
 { apply Z.le_lt_trans with (X*(65*X)). apply Z.le_trans with (m*(65*X));[apply Z.mul_le_mono_nonneg_l;lia|apply Z.mul_le_mono_nonneg_r;lia].
   replace (X^3) with (X*(X*X)) by ring. assert (0<X*X) by nia. nia. }
 assert (D:m*(8*(65536*X^4))<m*x') by (replace (m*(8*(65536*X^4))) with (262144*X^3*(2*m*X)) by ring;lia).
 apply Z.mul_lt_mono_pos_l in D;lia.
Qed.
(* THE FACTOR IS BELOW FOUR, strictly, as soon as x is over m E *)
Theorem below_four : 0<=E -> 0<x -> m*E<=x -> x'<262144*X^3*x.
Proof.
 intros E0 X0 Hx. pose proof four_up as H. pose proof m2 as M. assert (P3:0<m^3) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:0<262144*X^3) by (apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 apply (proj2 (Z.mul_lt_mono_pos_l (m^3) _ _ P3)). refine (Z.le_lt_trans _ _ _ H _).
 replace ((m-1)*(m*m-1)*(262144*X^3)*(x+E)) with (262144*X^3*((m-1)*(m*m-1)*(x+E))) by ring.
 replace (m^3*(262144*X^3*x)) with (262144*X^3*(m*(m*m)*x)) by ring. apply Z.mul_lt_mono_pos_l;[exact Y|].
 replace ((m-1)*(m*m-1)*(x+E)) with ((m-1)*(m*m-1)*x+(m-1)*(m*m-1)*E) by ring.
 assert (A:(m-1)*(m*m-1)*E<=(m*m-1)*(m*E)) by (replace ((m-1)*(m*m-1)*E) with ((m*m-1)*((m-1)*E)) by ring;apply Z.mul_le_mono_nonneg_l;lia).
 assert (B:(m*m-1)*(m*E)<=(m*m-1)*x) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (m*(m*m)*x) with ((m-1)*(m*m-1)*x+(m*m+m-1)*x) by ring. assert (0<m*x) by nia. nia.
Qed.
End Link.
