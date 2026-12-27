From L3 Require Import e184_to_e227_upper e232_to_e493_land e252_to_e391_range e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e491_to_e706_join
 e516_to_e715_compare e565_to_exv_law e697_to_h22_four e774_to_xf2_cut exv_to_exv_rows exv_to_yb1_paid x06_to_xy2_step x12_to_yb7_date
 xs7_to_xw4_visit xw1_to_xx7_cover xw5_to_yb1_own xw9_base_to_base xw9_eight_to_top xy4_to_zh5_dates xy9_clock_to_clock.
(* The row above a line row that ends over its ceiling at a date 0 mod 4 is over its toll at its deadline. The masses lG are used (no divisibility, no
   deck).
   base_up : by the identity between a row and the row above it, a mass at the ceiling (X <= 8 c) of one row gives 22000 X^4 of the next at marker 0; its
   size is 65536 X^4. up_mass : that for the rows lG. up_pays : row i+1 is over its toll at its deadline; tie_pays : so a tied row i+1 pays. All hold for
   any last call m, with 49 <= the date below. *)
From L3 Require lin3e27_geo lin3e9_unit lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3w11_mass.massR.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation massR := lin3w11_mass.massR.
Local Notation threshold := lin3e304_many.threshold.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation mm := lin3exv_law.mm.
Local Notation Sp := lin3exv_law.Sp.
Local Notation Gr := lin3exv_law.Gr.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lOk := lin3yb1_date.lOk.
Local Notation lCeil := lin3yb1_date.lCeil.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation lX := lin3yb1_date.lX.
Local Notation tollL := lin3e227_upper.tollL.
Lemma cube_low m : 2^41<=m -> 3*m^3<=4*((m*m-1)*(m-1)).
Proof. change (2^41) with 2199023255552. intro M. nia. Qed.
Lemma quart_high X : 128<=X -> 32*(22000*X^4+65*X)<=3*((262144*X^3-4096*X^2)*X).
Proof.
 intro H. replace ((262144*X^3-4096*X^2)*X) with (262144*X^4-4096*(X*(X*X))) by ring. replace (X^4) with (X*(X*(X*X))) by ring.
 assert (A:128*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia). assert (B:X*(128*X)<=X*(X*X)) by (apply Z.mul_le_mono_nonneg_l;lia). assert (C:128*(X*(X*X))<=X*(X*(X*X))) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;nia|lia]). nia.
Qed.
Lemma gr_low1 l X : 2^20<=l -> 1<=X -> (mm l*mm l-1)*((mm l-1)*(262144*X^3-4096*X^2))<=Gr l X.
Proof.
 intros L X1. pose proof (lin3exv_law.mm_big l L) as (M2 & _ & _). pose proof (lin3exv_law.four_unit l) as F. change (2^20) with 1048576 in L. change (2^41) with 2199023255552 in M2. unfold lin3exv_law.Gr. set (m:=mm l) in *. clearbody m.
 assert (N0:0<m*m-1) by nia.
 assert (H:2048*(4*l+1)*X^2+128*X<=(m-1)*(4096*X^2)).
 { rewrite <-F. replace (X^2) with (X*X) by ring. assert (A:1*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (0<=X*X) by lia. replace ((4*l+1)*(l-1)*(4096*(X*X))) with ((4*l+1)*(X*X)*(4096*(l-1))) by ring.
   replace (2048*(4*l+1)*(X*X)) with ((4*l+1)*(X*X)*2048) by ring. assert (Q:128*X<=(4*l+1)*(X*X)*128) by nia.
   apply Z.le_trans with ((4*l+1)*(X*X)*2176);[lia|]. apply Z.mul_le_mono_nonneg_l;[nia|lia]. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (m*m-1) ltac:(lia) H) as H2.
 assert (P:0<=4*l*m) by (apply Z.mul_nonneg_nonneg;lia).
 replace ((m*m-1)*((m-1)*(262144*X^3-4096*X^2))) with ((m*m-1)*((m-1)*(262144*X^3))-(m*m-1)*((m-1)*(4096*X^2))) by ring.
 replace ((m*m-1)*((m-1)*(262144*X^3)-2048*(4*l+1)*X^2-128*X)) with ((m*m-1)*((m-1)*(262144*X^3))-(m*m-1)*(2048*(4*l+1)*X^2+128*X)) by ring.
 clear - H2 P M2 L. revert H2. generalize ((m*m-1)*((m-1)*(262144*X^3))) ((m*m-1)*((m-1)*(4096*X^2))) ((m*m-1)*(2048*(4*l+1)*X^2+128*X)). intros. lia.
Qed.
Theorem base_up k n G c : (7<=k)%nat -> 0<=c -> 4^Z.of_nat (PL k (S n))<=8*c -> 16336*((lamT n-1)*c)<=G ->
 mm (lamT n)^3*(16336*lin3e27_geo.vL (lamT (S n)) (kapT k (S n)) (22000*(4^Z.of_nat (PL k (S n)))^4))<=Sp (lamT n)*Gr (lamT n) (4^Z.of_nat (PL k (S n)))*G.
Proof.
 intros K C0 Hc HG. pose proof (lin3w11_mass.lam_big n) as L. pose proof (proj1 (lin3exv_law.mm_big _ L)) as Mb. pose proof (lin3exv_law.sp_unit (lamT n)) as Su.
 set (X:=4^Z.of_nat (PL k (S n))) in *.
 assert (X1:128<=X). { unfold X. pose proof (proj1 (lin3e38_lvl.regPL k (S n) ltac:(lia))) as P9. apply Z.le_trans with (4^4);[vm_compute;discriminate|apply Z.pow_le_mono_r;lia]. }
 pose proof (gr_low1 (lamT n) X L ltac:(lia)) as Gl.
 pose proof (lin3exv_rows.kap_small k (S n) (PeanoNat.Nat.lt_le_incl _ _ K)) as Kp. rewrite (lin3exv_rows.lam_S n) in Kp.
 unfold lin3e27_geo.vL. rewrite (lin3exv_rows.lam_S n). fold X in Kp |- *. clearbody X.
 revert L Mb Su Gl Kp HG. generalize (kapT k (S n)) (Sp (lamT n)) (Gr (lamT n) X) (mm (lamT n)). generalize (lamT n). clear K. intros l kp s g m L Mb Su Gl Kp HG.
 change (2^20) with 1048576 in L. change (2^41) with 2199023255552 in Mb.
 assert (N0:0<m*m-1) by (clear - Mb;pose proof (Z.mul_le_mono_nonneg 2 m 2 m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));lia).
 assert (S0:0<s) by (destruct (Z_lt_le_dec 0 s) as [H|H];[exact H|exfalso;pose proof (Z.mul_nonpos_nonneg s (l-1) H ltac:(lia));lia]).
 assert (T:(m*m-1)*(22000*X^4)+kp<=(m*m-1)*(22000*X^4+65*X)).
 { rewrite (Z.mul_add_distr_l (m*m-1)). lia. }
 pose proof (cube_low m Mb) as Cu. pose proof (quart_high X X1) as Qu.
 set (A:=262144*X^3-4096*X^2) in *. assert (A0:0<=A). { unfold A. replace (262144*X^3-4096*X^2) with ((262144*X-4096)*(X*X)) by ring. apply Z.mul_nonneg_nonneg;[lia|nia]. }
 set (Y:=22000*X^4+65*X) in *. assert (Y0:0<=Y). { unfold Y. assert (0<=X^4) by (apply Z.pow_nonneg;lia). lia. }
 set (B:=(m*m-1)*(m-1)) in *. assert (B0:0<=B) by (unfold B;apply Z.mul_nonneg_nonneg;lia). assert (M3:0<=m^3) by (apply Z.pow_nonneg;lia).
 assert (F1:m^3*(32*Y)<=m^3*(3*(A*X))) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (AX:A*X<=A*(8*c)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (F2:(3*m^3)*(A*X)<=(4*B)*(A*X)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|exact Cu]).
 assert (F3:(4*B)*(A*X)<=(4*B)*(A*(8*c))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (F:m^3*Y<=B*A*c) by (replace ((4*B)*(A*(8*c))) with (32*(B*A*c)) in F3 by ring;(clear - A B F1 F2 F3 Mb X1 Y;lia)).
 assert (H1:m^3*((m*m-1)*Y)<=(m*m-1)*(B*A*c)) by (replace (m^3*((m*m-1)*Y)) with ((m*m-1)*(m^3*Y)) by ring;apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:m^3*((m*m-1)*(22000*X^4)+kp)<=m^3*((m*m-1)*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
 (* s g G >= s (m^2-1)(m-1)A * 16336 (l-1) c = 16336 (m^2-1) B A c *)
 assert (G0:0<=16336*((l-1)*c)) by (apply Z.mul_nonneg_nonneg;[(clear;lia)|apply Z.mul_nonneg_nonneg;(clear - C0 L;lia)]).
 assert (H3:(s*(B*A))*(16336*((l-1)*c))<=(s*g)*G).
 { assert (P0:0<=s*(B*A)) by (repeat apply Z.mul_nonneg_nonneg;(clear - A A0 Mb N0 S0;lia)). assert (P1:s*(B*A)<=s*g) by (apply Z.mul_le_mono_nonneg_l;[lia|]; unfold B; replace ((m*m-1)*(m-1)*A) with ((m*m-1)*((m-1)*A)) by ring;exact Gl).
   apply Z.mul_le_mono_nonneg;assumption. }
 replace ((s*(B*A))*(16336*((l-1)*c))) with (16336*((s*(l-1))*(B*A*c))) in H3 by ring. rewrite Su in H3.
 replace (m^3*(16336*((m*m-1)*(22000*X^4)+kp))) with (16336*(m^3*((m*m-1)*(22000*X^4)+kp))) by ring. lia.
Qed.
Lemma mm_pos n : 0<mm (lamT n)^3.
Proof. apply Z.pow_pos_nonneg;[|lia]. pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big n))) as M. change (2^41) with 2199023255552 in M. lia. Qed.
Lemma lG_mono k i u a v b : (7<=k)%nat -> (a<=u)%nat -> (b<=v)%nat -> (u<=v)%nat -> (a<=b)%nat -> lG k i u a<=lG k i v b.
Proof.
 intros K A B U I. unfold lin3yb1_date.lG. apply Z.mul_le_mono_nonneg_r;[exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k i ltac:(lia)))|].
 apply lin3e555_order.gain_order;try assumption. pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20) with 1048576 in L. lia.
Qed.
Lemma half_le u : (u/2<=u)%nat. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma ceil_big k i : (7<=k)%nat -> 0<=lCeil k i /\ 4^Z.of_nat (lSz k i)<=8*(lCeil k i+1) /\ 4^Z.of_nat (lSz k i)<=5*(lCeil k i+1).
Proof.
 intro K. unfold lin3yb1_date.lCeil,lin3yb1_date.lSz. pose proof (lin3w11_rows.size_ge k i (PeanoNat.Nat.lt_le_incl _ _ K)) as P. pose proof (lin3w11_rows.size_pow _ P) as Pw.
 set (X:=4^Z.of_nat (PL k (S (S i)))) in *. set (Q:=Z.of_nat (PL k (S (S i)))) in *. assert (Q0:0<=Q) by apply Zle_0_nat. clearbody X Q.
 pose proof (Z.div_mod (X-(12*Q+16)) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (X-(12*Q+16)) 4 ltac:(lia)) as M. set (c:=(X-(12*Q+16))/4) in *. clearbody c. lia.
Qed.
Lemma over_mass k i u : lOk k i u=false -> 16336*threshold k (S i)<=lG k i u (u/2).
Proof. intro H. destruct (Z_lt_ge_dec (lG k i u (u/2)) (16336*threshold k (S i))) as [G|G];[|lia]. apply lin3yb1_date.ok_mass in G. rewrite G in H. discriminate. Qed.
Lemma thr_split k i : threshold k (S i)=(lamT (S i)-1)*(lCeil k i+1)+kapT k (S i). Proof. reflexivity. Qed.
Lemma x_ge k i u a v : 16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) v<=lG k i u a -> v<=lX k i u a.
Proof. intro H. destruct (Z_lt_ge_dec (lX k i u a) v) as [G|G];[|lia]. apply lin3yb1_date.x_lt in G. lia. Qed.
Lemma marks_mass k i M v : (7<=k)%nat -> (4<=M)%nat -> 0<=v -> 16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) v<=lG k i M 0 -> 16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) (81*v)<=lG k i M 4.
Proof.
 intros K HM V0 H. pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20) with 1048576 in L. pose proof (lin3xz2_num.gain_marks (lamT (S i)) M ltac:(lia) HM) as G. pose proof (lin3w11_mass.massR_pos k i ltac:(lia)) as W. pose proof (proj1 (lin3exv_rows.kap_small k (S i) (PeanoNat.Nat.lt_le_incl _ _ K))) as Kp.
 unfold lin3yb1_date.lG in *. assert (A:81*(gainAt (lamT (S i)) M 0*massR k i)<=gainAt (lamT (S i)) M 4*massR k i) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 unfold lin3e27_geo.vL in *. replace ((lamT (S i)-1)*(81*v)) with (81*((lamT (S i)-1)*v)) by ring. lia.
Qed.
Theorem up_mass k m i : (7<=k)%nat -> (49<=lU k m i)%nat -> (lU k m i mod 4=0)%nat -> (lU k m i<lM k m i)%nat ->
 16336*lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) (22000*(4^Z.of_nat (lSz k i))^4)<=lG k (S i) (lM k m (S i)) 0.
Proof.
 intros K L49 M4 Lt. set (u:=lU k m i) in *. destruct (lin3exv_dates.quarter u M4 ltac:(lia)) as (t & T3 & Eu & Eh & Et).
 destruct (proj1 (proj2 (lin3yb1_date.date_line k m i))) as [E|E];[fold u in E;lia|]. fold u in E.
 assert (Ov:lOk k i u=false) by (unfold lin3yb1_date.lOk;apply Z.leb_gt;exact E). apply over_mass in Ov. rewrite thr_split in Ov.
 pose proof (proj1 (lin3exv_rows.kap_small k (S i) (PeanoNat.Nat.lt_le_incl _ _ K))) as Kp. destruct (ceil_big k i K) as (C0 & C8 & _).
 change (lM k m (S i)) with (thirdLength u). rewrite Et. rewrite Eh,Eu in Ov.
 pose proof (lin3yb1_zero.mass_row k i t T3) as Id.
 pose proof (base_up k (S i) (lG k i (4*t) (2*t)) (lCeil k i+1) K ltac:(lia) C8 ltac:(lia)) as Th. rewrite <-Id in Th.
 exact (proj2 (Z.mul_le_mono_pos_l _ _ _ (mm_pos (S i))) Th).
Qed.
Lemma size_up k i : 4^Z.of_nat (lSz k (S i))=65536*(4^Z.of_nat (lSz k i))^4. Proof. exact (lin3exv_rows.size_S k (S (S i))). Qed.
Lemma toll_most k i : (7<=k)%nat -> 3*tollL (lSz k i)<=32*4^Z.of_nat (lSz k i).
Proof. intro K. pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as T. unfold lin3yb1_date.lSz. lia. Qed.
Theorem up_pays k m i : (7<=k)%nat -> (49<=lU k m i)%nat -> (lU k m i mod 4=0)%nat -> (lU k m i<lM k m i)%nat -> tollL (lSz k (S i))<=lP k (S i) (lM k m (S i)).
Proof.
 intros K L M4 Lt. set (D:=lM k m (S i)).
 assert (M8:(8<=D)%nat) by (unfold D;change (lM k m (S i)) with (thirdLength (lU k m i));unfold lin3e565_tail.thirdLength;apply (Nat.div_le_lower_bound (lU k m i-9) 4 8);lia).
 assert (X0:0<=(4^Z.of_nat (lSz k i))^4) by (apply Z.pow_nonneg,Z.pow_nonneg;lia).
 pose proof (marks_mass k (S i) D (22000*(4^Z.of_nat (lSz k i))^4) K ltac:(lia) ltac:(lia) (up_mass k m i K L M4 Lt)) as H.
 pose proof (lG_mono k (S i) D 4 D (D/2) K ltac:(clear - D M8;lia) (half_le D) (le_n _) ltac:(apply Nat.div_le_lower_bound;(clear - D M8;lia))) as Mo.
 pose proof (x_ge _ _ _ _ _ (Z.le_trans _ _ _ H Mo)) as V. change (lX k (S i) D (D/2)) with (lP k (S i) D) in V.
 pose proof (toll_most k (S i) K) as T. rewrite size_up in T. lia.
Qed.
Theorem tie_pays k m i : (7<=k)%nat -> (49<=lU k m i)%nat -> (lU k m i mod 4=0)%nat -> (lU k m i<lM k m i)%nat -> lU k m (S i)=lM k m (S i) -> tollL (lSz k (S i))<=lP k (S i) (lU k m (S i)).
Proof. intros K L M4 Lt E. rewrite E. exact (up_pays k m i K L M4 Lt). Qed.
(* At the root's own last call. *)
Lemma date49 k i : (9<=k)%nat -> (i+5<=k)%nat -> (49<=lU k (rootM k) i)%nat.
Proof. intros K I. pose proof (lin3yb1_date.low_line k (rootM k) (lin3xy9_top.low_natural k ltac:(lia)) i I). pose proof (lin3yb1_date.Lk_low (k-5-i)). lia. Qed.
