(* lin3yb9_tie (stage lin3yb9): THE ROW ABOVE A ONE-SHORT CARRY ROW OF THE LINE IS TIED, always.
   up_cap     : a row unpaid at a date u = 0 mod 4 gives the next row at most 44 tops of mass (marker 0, at that row's deadline thirdLength u).
   under_half : one date before its deadline the next row is still under its ceiling, if 14 2^(u/4) <= its factor;  near_tied : lin3xy9_far.nearAt with u = 0 mod 4 -> the date of row i+1 is its deadline.
   So the pair (one-short carry row, tied row over it) is not an exception on the line: it is the only form of a one-short carry row.  With lin3xz5_up.tie_paysR the tied row is paid there.
   Any m; numbers only.  No level, no step bound. *)
From L3 Require lin3xy9_far lin3xz5_up lin3exv_dates lin3yb1_date lin3yb1_own lin3yb1_zero lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3e38_lvl lin3e39_inst lin3e304_many lin3e27_geo lin3e565_tail lin3h78_wide lin3e227_upper.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3exv_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation threshold := lin3e304_many.threshold.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation massR := lin3w11_mass.massR.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lOk := lin3yb1_date.lOk.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation lCeil := lin3yb1_date.lCeil.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma cap_alg m s g X G G' l l' : 2<=m -> 0<X -> 0<s -> s*(l-1)=m*m-1 -> l'=m*m -> 0<=g<=(m*m-1)*((m-1)*(262144*X^3)) -> m^3*G'=s*g*G -> 0<=G<16336*((l-1)*(11*X)) ->
 G'<16336*((l'-1)*(44*(65536*X^4))).
Proof.
 intros M X0 S0 Su -> Gg Id Gb. assert (N0:0<m*m-1) by nia. assert (M3:0<m^3) by (apply Z.pow_pos_nonneg;lia). assert (X3:0<X^3) by (apply Z.pow_pos_nonneg;lia).
 set (A:=262144*X^3) in *. assert (A0:0<A) by (unfold A;lia). set (B:=(m*m-1)*(m-1)) in *. assert (B0:0<B) by (unfold B;nia). assert (Bm:B<m^3) by (unfold B;replace (m^3) with (m*m*m) by ring;nia).
 assert (H1:(s*g)*G<=(s*(B*A))*G). { apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_l;[lia|]. unfold B. replace ((m*m-1)*(m-1)*A) with ((m*m-1)*((m-1)*A)) by ring. lia. }
 assert (P0:0<s*(B*A)) by (repeat apply Z.mul_pos_pos;lia).
 assert (H2:(s*(B*A))*G<(s*(B*A))*(16336*((l-1)*(11*X)))) by (apply Z.mul_lt_mono_pos_l;[exact P0|lia]).
 replace ((s*(B*A))*(16336*((l-1)*(11*X)))) with ((s*(l-1))*(16336*(11*(A*X)))*B) in H2 by ring. rewrite Su in H2.
 assert (C0:0<(m*m-1)*(16336*(11*(A*X)))) by (repeat apply Z.mul_pos_pos;lia).
 assert (H3:((m*m-1)*(16336*(11*(A*X))))*B<((m*m-1)*(16336*(11*(A*X))))*m^3) by (apply Z.mul_lt_mono_pos_l;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l (m^3) _ _ M3)). rewrite Id.
 replace (m^3*(16336*((m*m-1)*(44*(65536*X^4))))) with (((m*m-1)*(16336*(11*(A*X))))*m^3) by (unfold A;ring). lia.
Qed.
Lemma gr_nn m X : 2<=m -> 1<=X -> 0<=(m*m-1)*((m-1)*(262144*X^3-4096*X^2)).
Proof.
 intros M X1. replace (262144*X^3-4096*X^2) with ((262144*X-4096)*(X*X)) by ring. assert (N0:0<=m*m-1) by nia.
 apply Z.mul_nonneg_nonneg;[exact N0|]. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia].
Qed.
Theorem up_cap k i t : (7<=k)%nat -> (3<=t)%nat -> lP k i (4*t)<tollL (lSz k i) -> lG k (S i) (t-3) 0<16336*((lamT (S (S i))-1)*(44*4^Z.of_nat (lSz k (S i)))).
Proof.
 intros K T Lo. assert (H2t:(4*t/2=2*t)%nat) by (symmetry;apply (Nat.div_unique (4*t) 2 (2*t) 0);lia). unfold lin3yb1_date.lP in Lo. rewrite H2t in Lo. apply lin3yb1_date.x_lt in Lo.
 pose proof (lin3w11_mass.lam_big (S i)) as L. pose proof (mm_big _ L) as (Mb & _). change (2^41) with 2199023255552 in Mb.
 pose proof (lin3exv_rows.kap_small k (S i) ltac:(lia)) as Kp.
 pose proof (lin3w11_rows.size_ge k i ltac:(lia)) as P9. pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Tf. pose proof (lin3w11_rows.size_pow _ P9) as Pw.
 assert (Xs:65536*4^Z.of_nat (PL k (S i))<=4^Z.of_nat (PL k (S (S i)))).
 { rewrite (lin3exv_rows.size_S k (S i)). assert (A:1<=4^Z.of_nat (PL k (S i))) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=4^Z.of_nat (PL k (S i))) in *. clearbody y.
   apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite <-(Z.pow_1_r y) at 1. apply Z.pow_le_mono_r;lia. }
 pose proof (lin3w11_mass.massR_pos k i ltac:(lia)) as W. assert (G0:0<=lG k i (4*t) (2*t)) by (unfold lin3yb1_date.lG;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn;change (2^20) with 1048576 in L;lia|lia]).
 change (lSz k i) with (PL k (S (S i))) in *. rewrite (lin3xz5_up.size_up k i). change (lSz k i) with (PL k (S (S i))).
 pose proof (lin3yb1_zero.mass_row k i t T) as Id.
 assert (X0:0<4^Z.of_nat (PL k (S (S i)))) by lia.
 assert (Mx:mm (lamT (S i))<=4^Z.of_nat (PL k (S (S i)))).
 { refine (Z.le_trans _ _ _ (lin3exv_rows.mm_small k (S i) K) _). assert (1<=4^Z.of_nat (PL k (S i))) by (apply (Z.pow_le_mono_r 4 0);lia). lia. }
 pose proof (gr_up (lamT (S i)) _ L Mx) as Gu. pose proof (lin3xz5_up.gr_low1 (lamT (S i)) (4^Z.of_nat (PL k (S (S i)))) L ltac:(lia)) as Gl.
 assert (Gb:0<=Gr (lamT (S i)) (4^Z.of_nat (PL k (S (S i))))<=(mm (lamT (S i))*mm (lamT (S i))-1)*((mm (lamT (S i))-1)*(262144*(4^Z.of_nat (PL k (S (S i))))^3))).
 { split;[|exact Gu]. refine (Z.le_trans _ _ _ _ Gl). apply gr_nn;[clear - Mb;lia|clear - X0;lia]. }
 refine (cap_alg (mm (lamT (S i))) _ _ _ _ _ (lamT (S i)) _ ltac:(lia) X0 (sp0 _ L) (sp_unit _) (lin3exv_rows.lam_S (S i)) Gb Id (conj G0 _)).
 refine (Z.lt_le_trans _ _ _ Lo _). unfold vL. apply Z.mul_le_mono_nonneg_l;[lia|].
 set (X:=4^Z.of_nat (PL k (S (S i)))) in *. set (Y:=4^Z.of_nat (PL k (S i))) in *. set (T0:=tollL (PL k (S (S i)))) in *. assert (Tx:T0+65*Y<=11*X) by lia.
 change (2^20) with 1048576 in L. pose proof (Z.mul_le_mono_nonneg_l _ _ (lamT (S i)-1) ltac:(lia) Tx) as Q. lia.
Qed.
Lemma four_two_pow a v : (2*a<=v)%nat -> 4^Z.of_nat a<=2^Z.of_nat v.
Proof. intro H. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. Qed.
Lemma gain_back l v a : 1<=l -> (a<=v)%nat -> l*gainAt l v a<=4^Z.of_nat a*gainAt l (S v) 0.
Proof.
 intros L A. unfold gainAt,muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l,Nat.sub_0_r.
 replace (Z.of_nat (S v)) with (Z.of_nat (v-a)+Z.of_nat a+1) by lia. rewrite !Z.pow_add_r,Z.pow_1_r by lia.
 assert (P:(4*l-3)^Z.of_nat a<=4^Z.of_nat a*l^Z.of_nat a) by (rewrite <-Z.pow_mul_l;apply Z.pow_le_mono_l;lia).
 assert (B:0<=l*l^Z.of_nat (v-a)) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ B P) as Q. nia.
Qed.
(* a row with at most 44 tops at marker 0 of its deadline S v is under its ceiling at the date v *)
Theorem under_half k j v : (7<=k)%nat -> 220*2^Z.of_nat v<=lamT (S j) -> lG k j (S v) 0<16336*((lamT (S j)-1)*(44*4^Z.of_nat (lSz k j))) -> lOk k j v=true.
Proof.
 intros K Hv Hg. apply lin3yb1_date.ok_mass. rewrite lin3xz5_up.thr_split. destruct (lin3xz5_up.ceil_big k j K) as (_ & _ & C5).
 pose proof (proj1 (lin3exv_rows.kap_small k (S j) K)) as Kp. pose proof (lin3w11_mass.massR_pos k j ltac:(lia)) as W. pose proof (lin3w11_mass.lam_big (S j)) as L. change (2^20) with 1048576 in L.
 pose proof (gain_back (lamT (S j)) v (v/2) ltac:(lia) (lin3xz5_up.half_le v)) as Gb. pose proof (four_two_pow (v/2) v ltac:(pose proof (Nat.div_mod_eq v 2);lia)) as P4.
 unfold lin3yb1_date.lG in *. set (X:=4^Z.of_nat (lSz k j)) in *. assert (X0:0<X) by (apply Z.pow_pos_nonneg;lia). set (c:=lCeil k j+1) in *. set (l:=lamT (S j)) in *. set (w:=massR k j) in *.
 set (g:=gainAt l v (v/2)) in *. set (g0:=gainAt l (S v) 0) in *. assert (P0:0<4^Z.of_nat (v/2)) by (apply Z.pow_pos_nonneg;lia). set (a:=4^Z.of_nat (v/2)) in *. clearbody a X c w g g0 l.
 apply (proj2 (Z.mul_lt_mono_pos_l l _ _ ltac:(lia))).
 assert (S1:(l*g)*w<=(a*g0)*w) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (S2:a*(g0*w)<a*(16336*((l-1)*(44*X)))) by (apply Z.mul_lt_mono_pos_l;lia).
 assert (S3:(16336*((l-1)*X))*(44*(5*a))<=(16336*((l-1)*X))*l) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]|lia]).
 assert (S4:(l*(16336*(l-1)))*X<=(l*(16336*(l-1)))*(5*c)) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|exact C5]).
 assert (S5:0<=l*kapT k (S j)) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Lemma ok_down k j h v : (7<=k)%nat -> (h<=v)%nat -> lOk k j v=true -> lOk k j h=true.
Proof.
 intros K H O. apply lin3yb1_date.ok_mass. apply lin3yb1_date.ok_mass in O. refine (Z.le_lt_trans _ _ _ _ O).
 apply lin3xz5_up.lG_mono;[exact K|apply lin3xz5_up.half_le|apply lin3xz5_up.half_le|exact H|apply Nat.Div0.div_le_mono;exact H].
Qed.
Lemma pow_big l t : 1048576<=l -> (4<=t)%nat -> 3^Z.of_nat (2*t)<55*l -> 220*2^Z.of_nat (t-4)<=mm l*mm l.
Proof.
 intros L T H. assert (A:2^Z.of_nat (t-4)<=3^Z.of_nat (2*t)).
 { apply Z.le_trans with (3^Z.of_nat (t-4));[apply Z.pow_le_mono_l;lia|apply Z.pow_le_mono_r;lia]. }
 assert (M:l<=mm l) by (unfold mm,muL;nia). assert (M2:l*l<=mm l*mm l) by (apply Z.mul_le_mono_nonneg;lia). nia.
Qed.
Theorem tied_over k m i : (7<=k)%nat -> (49<=lU k m i)%nat -> (lU k m i mod 4=0)%nat -> lP k i (lU k m i)<tollL (lSz k i) -> 3^Z.of_nat (lU k m i/2)<55*lamT (S i) -> lU k m (S i)=lM k m (S i).
Proof.
 intros K L49 M4 Lo Nr. destruct (lin3exv_dates.quarter (lU k m i) M4 ltac:(lia)) as (t & T3 & Eu & Eh & Et). rewrite Eu in Lo. rewrite Eh in Nr.
 pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20) with 1048576 in L.
 pose proof (up_cap k i t K T3 Lo) as Cap. pose proof (pow_big _ t L ltac:(lia) Nr) as Pb. rewrite <-(lin3exv_rows.lam_S (S i)) in Pb.
 replace (t-3)%nat with (S (t-4)) in Cap by lia. pose proof (under_half k (S i) (t-4) K Pb Cap) as O.
 apply Nat.le_antisymm;[exact (lin3yb1_date.date_dead k m (S i))|]. apply (lin3yb1_date.date_ge k m (S i) _ (le_n _)).
 intros h H. change (lM k m (S i)) with (thirdLength (lU k m i)) in H. rewrite Et in H. exact (ok_down k (S i) h (t-4) K ltac:(lia) O).
Qed.
(* THE PAIR, at the root's last call *)
Theorem near_tied k i : (9<=k)%nat -> (i+5<=k)%nat -> lin3xy9_far.nearAt k (rootM k) i -> (lU k (rootM k) i mod 4=0)%nat -> lU k (rootM k) (S i)=lM k (rootM k) (S i).
Proof. intros K I (_ & _ & (_ & Lo) & B) M4. exact (tied_over k (rootM k) i ltac:(lia) (lin3xz5_up.date49 k i K I) M4 Lo B). Qed.
