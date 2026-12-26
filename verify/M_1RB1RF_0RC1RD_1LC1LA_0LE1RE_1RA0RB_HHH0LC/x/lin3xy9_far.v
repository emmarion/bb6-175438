(* lin3xy9_far, by hand (stage lin3xy9): HOW NEAR ITS DEADLINE A ROW OF THE LINE CAN BE, m = rootM k, every k >= 9, any residue.  Line twin of lin3xy1_near / lin3xy7_far, on the masses lG (no divisibility needed).
   thr_up     : lin3exv's identity between a row and the row above it, applied to the ceilings: a mass at the ceiling of one row gives one at the ceiling of the next.
   zero_lineU : every row is over its ceiling with marker 0 at its deadline.   cut_lineU : every row is over its ceiling at its date, tied or not.
   two_far    : row two's date is at least five before its deadline.
   near_bound : an unpaid row (price < toll) one date before its deadline has 3^(date/2) < 55 * lamT (S i);  so i >= 3 and k <= 2i+5.
   nearRow    : THE ONE QUESTION, the same words on every route: S date = deadline and price < toll.   GAP_near k m : a row of the line in it, with the bounds proved here.
   near_split : an unpaid untied row with deadline <= date + 2 is two dates before it and not row two (lin3xy9_edge.two_law), or in GAP_near.
   edge_split, rest_split : the same for lin3yb1_kind.row_edge and for the date clause of lin3xy2_kind.rowRest.   No level, no step bound. *)
From L3 Require lin3h17_e546_cut lin3xw9_num lin3xw9_top lin3xw3_top lin3xy1_near lin3xy9_top lin3xy9_clock lin3yb1_date lin3yb1_own lin3yb1_zero lin3yb1_kind lin3xt8_root lin3h68_root lin3w13_rootg lin3w11_rows lin3w11_mass lin3exv_law lin3exv_rows
  lin3xv6_kind lin3e555_order lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e304_many lin3e547_product lin3e547_product lin3e259_index lin3e9_unit lin3e227_upper lin3h78_wide lin3e223_place lin3e565_tail lin3e41_tow lin3e41_fin lin3xu0_row lin3xv6_kind.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3w11_mass.massR.
Lemma cube_low m : 2^41<=m -> 3*m^3<=4*((m*m-1)*(m-1)).
Proof. change (2^41) with 2199023255552. intro M. nia. Qed.
Lemma quart_low X : 128<=X -> 32*(16384*X^4+65*X)<=3*((262144*X^3-4096*X^2)*X).
Proof.
 intro H. replace ((262144*X^3-4096*X^2)*X) with (262144*X^4-4096*(X*(X*X))) by ring. replace (X^4) with (X*(X*(X*X))) by ring.
 assert (A:128*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia). assert (B:X*(128*X)<=X*(X*X)) by (apply Z.mul_le_mono_nonneg_l;lia). assert (C:128*(X*(X*X))<=X*(X*(X*X))) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;nia|lia]). nia.
Qed.
(* lin3exv_law.gr_low without its section's row values *)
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
Theorem thr_up k n G c : (7<=k)%nat -> 0<=c -> 4^Z.of_nat (PL k (S n))<=8*c -> 16336*((lamT n-1)*c)<=G ->
 mm (lamT n)^3*(16336*threshold k (S n))<=Sp (lamT n)*Gr (lamT n) (4^Z.of_nat (PL k (S n)))*G.
Proof.
 intros K C0 Hc HG. pose proof (lin3w11_mass.lam_big n) as L. pose proof (proj1 (lin3exv_law.mm_big _ L)) as Mb. pose proof (lin3exv_law.sp_unit (lamT n)) as Su.
 set (X:=4^Z.of_nat (PL k (S n))) in *.
 assert (X1:128<=X). { unfold X. pose proof (proj1 (lin3e38_lvl.regPL k (S n) ltac:(lia))) as P9. apply Z.le_trans with (4^4);[vm_compute;discriminate|apply Z.pow_le_mono_r;lia]. }
 pose proof (gr_low1 (lamT n) X L ltac:(lia)) as Gl.
 pose proof (lin3exv_rows.kap_small k (S n) K) as Kp. rewrite (lin3exv_rows.lam_S n) in Kp.
 unfold threshold,lin3e27_geo.vL. cbv zeta. rewrite (lin3exv_rows.lam_S n). rewrite (lin3exv_rows.size_S k (S n)). fold X in Kp |- *.
 set (Q:=Z.of_nat (PL k (S (S n)))). assert (Q0:0<=Q) by apply Zle_0_nat. pose proof (Z.mul_div_le (65536*X^4-(12*Q+16)) 4 ltac:(lia)) as D. set (c':=(65536*X^4-(12*Q+16))/4) in *. clearbody c' X Q.
 revert L Mb Su Gl Kp HG. generalize (kapT k (S n)) (Sp (lamT n)) (Gr (lamT n) X) (mm (lamT n)). generalize (lamT n). clear K. intros l kp s g m L Mb Su Gl Kp HG.
 change (2^20) with 1048576 in L. change (2^41) with 2199023255552 in Mb.
 assert (N0:0<m*m-1) by (clear - Mb;pose proof (Z.mul_le_mono_nonneg 2 m 2 m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));lia).
 assert (S0:0<s) by (destruct (Z_lt_le_dec 0 s) as [H|H];[exact H|exfalso;pose proof (Z.mul_nonpos_nonneg s (l-1) H ltac:(lia));lia]).
 assert (T:(m*m-1)*(c'+1)+kp<=(m*m-1)*(16384*X^4+65*X)).
 { assert (E:(m*m-1)*(c'+1)<=(m*m-1)*(16384*X^4)) by (apply Z.mul_le_mono_nonneg_l;lia). rewrite Z.mul_add_distr_l. lia. }
 pose proof (cube_low m Mb) as Cu. pose proof (quart_low X X1) as Qu.
 set (A:=262144*X^3-4096*X^2) in *. assert (A0:0<=A). { unfold A. replace (262144*X^3-4096*X^2) with ((262144*X-4096)*(X*X)) by ring. apply Z.mul_nonneg_nonneg;[lia|nia]. }
 set (Y:=16384*X^4+65*X) in *. assert (Y0:0<=Y). { unfold Y. assert (0<=X^4) by (apply Z.pow_nonneg;lia). lia. }
 set (B:=(m*m-1)*(m-1)) in *. assert (B0:0<=B) by (unfold B;apply Z.mul_nonneg_nonneg;lia). assert (M3:0<=m^3) by (apply Z.pow_nonneg;lia).
 assert (F1:m^3*(32*Y)<=m^3*(3*(A*X))) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (AX:A*X<=A*(8*c)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (F2:(3*m^3)*(A*X)<=(4*B)*(A*X)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|exact Cu]).
 assert (F3:(4*B)*(A*X)<=(4*B)*(A*(8*c))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (F:m^3*Y<=B*A*c) by (replace ((4*B)*(A*(8*c))) with (32*(B*A*c)) in F3 by ring;lia).
 assert (H1:m^3*((m*m-1)*Y)<=(m*m-1)*(B*A*c)) by (replace (m^3*((m*m-1)*Y)) with ((m*m-1)*(m^3*Y)) by ring;apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:m^3*((m*m-1)*(c'+1)+kp)<=m^3*((m*m-1)*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
 (* s g G >= s (m^2-1)(m-1)A * 16336 (l-1) c = 16336 (m^2-1) B A c *)
 assert (G0:0<=16336*((l-1)*c)) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
 assert (H3:(s*(B*A))*(16336*((l-1)*c))<=(s*g)*G).
 { assert (P0:0<=s*(B*A)) by (repeat apply Z.mul_nonneg_nonneg;lia). assert (P1:s*(B*A)<=s*g) by (apply Z.mul_le_mono_nonneg_l;[lia|]; unfold B; replace ((m*m-1)*(m-1)*A) with ((m*m-1)*((m-1)*A)) by ring;exact Gl).
   apply Z.mul_le_mono_nonneg;assumption. }
 replace ((s*(B*A))*(16336*((l-1)*c))) with (16336*((s*(l-1))*(B*A*c))) in H3 by ring. rewrite Su in H3.
 replace (m^3*(16336*((m*m-1)*(c'+1)+kp))) with (16336*(m^3*((m*m-1)*(c'+1)+kp))) by ring. lia.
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
 intro K. unfold lin3yb1_date.lCeil,lin3yb1_date.lSz. pose proof (lin3w11_rows.size_ge k i K) as P. pose proof (lin3w11_rows.size_pow _ P) as Pw.
 set (X:=4^Z.of_nat (PL k (S (S i)))) in *. set (Q:=Z.of_nat (PL k (S (S i)))) in *. assert (Q0:0<=Q) by apply Zle_0_nat. clearbody X Q.
 pose proof (Z.div_mod (X-(12*Q+16)) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (X-(12*Q+16)) 4 ltac:(lia)) as M. set (c:=(X-(12*Q+16))/4) in *. clearbody c. lia.
Qed.
Lemma over_mass k i u : lOk k i u=false -> 16336*threshold k (S i)<=lG k i u (u/2).
Proof. intro H. destruct (Z_lt_ge_dec (lG k i u (u/2)) (16336*threshold k (S i))) as [G|G];[|lia]. apply lin3yb1_date.ok_mass in G. rewrite G in H. discriminate. Qed.
Lemma mass_over k i u : 16336*threshold k (S i)<=lG k i u (u/2) -> lOk k i u=false.
Proof. intro H. destruct (lOk k i u) eqn:E;[|reflexivity]. apply lin3yb1_date.ok_mass in E. lia. Qed.
Lemma thr_split k i : threshold k (S i)=(lamT (S i)-1)*(lCeil k i+1)+kapT k (S i). Proof. reflexivity. Qed.
(* one row up *)
Lemma up_line0 k i u : (7<=k)%nat -> (9<=u)%nat -> 16336*threshold k (S i)<=lG k i u (u/2) -> 16336*threshold k (S (S i))<=lG k (S i) (thirdLength u) 0.
Proof.
 intros K U H. set (t:=((u+3)/4)%nat).
 assert (Tq:(u<=4*t /\ 3<=t /\ thirdLength u=t-3)%nat).
 { pose proof (Nat.div_mod (u+3) 4 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound (u+3) 4 ltac:(lia)). fold t in E. unfold lin3e565_tail.thirdLength.
   assert (((u-9)/4)%nat=(t-3)%nat) by (symmetry;apply Nat.div_unique with ((u+3) mod 4)%nat;lia). lia. }
 destruct Tq as (Ut & T3 & Et). rewrite Et.
 pose proof (lG_mono k i u (u/2) (4*t) (2*t) K (half_le u) ltac:(lia) Ut ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as Mo.
 pose proof (lin3yb1_zero.mass_row k i t T3) as Id. destruct (ceil_big k i K) as (C0 & C8 & _).
 pose proof (lin3exv_rows.kap_small k (S i) K) as Kp. rewrite thr_split in H.
 pose proof (thr_up k (S i) (lG k i (4*t) (2*t)) (lCeil k i+1) K ltac:(lia) C8 ltac:(lia)) as Th. rewrite <-Id in Th.
 exact (proj2 (Z.mul_le_mono_pos_l _ _ _ (mm_pos (S i))) Th).
Qed.
(* row two, from the root *)
Theorem zero_two k : (7<=k)%nat -> 16336*threshold k 1<=lG k 0 (S (rootM k)) 0.
Proof.
 intro K. pose proof (proj2 (lin3yb1_own.own_over k K)) as Ov. set (C:=lin3yb1_own.rootC k) in *. set (t:=(S (rootM k)+3)%nat).
 assert (Ct:(C<=4*t-1)%nat).
 { unfold t,lin3yb1_own.rootM. fold C. pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (Nl:~lin3h68_root.limitL true k (4*t-1)) by (intro H;apply Ov;exact (@lin3h17_e546_cut.prior_limit true k C (4*t-1) ltac:(lia) Ct H)).
 pose proof (lin3yb1_zero.mass_root k t ltac:(unfold t;lia)) as Id. replace (t-3)%nat with (S (rootM k)) in Id by (unfold t;lia).
 assert (Ge:16336*(lin3e547_product.limitMass k)<=gainAt (lamT 0) (4*t-1) (2*t)*lin3e547_product.startMass k).
 { rewrite <-(lin3xt8_root.line_root_mass k ltac:(lia)).
   assert (I:lin3e547_product.increase (4*t-1)=gainAt (lamT 0) (4*t-1) (2*t)).
   { unfold lin3e547_product.increase,lin3e259_index.markerAt. cbv zeta. rewrite Nat.sub_diag,Nat.add_0_l.
     replace ((4*t-1+1)/2)%nat with (2*t)%nat by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);unfold t;lia). reflexivity. }
   rewrite <-I. destruct (Z_le_gt_dec (lin3e547_product.increase (4*t-1)*lin3h68_root.startMassL true k) (lin3e547_product.limitMass k)) as [H|H];[exfalso;apply Nl;apply (proj2 (lin3h68_root.full_limitL true k _));exact H|]. lia. }
 rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form in Ge. pose proof (lin3w13_rootg.kap_nn k K) as Kn. change (lin3e223_place.upperP k) with (PL k 1) in Ge.
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as P9. pose proof (lin3w11_rows.size_pow _ P9) as Pw.
 set (Q:=Z.of_nat (PL k 1)) in *. assert (Q0:0<=Q) by apply Zle_0_nat. set (X:=4^Q) in *.
 pose proof (Z.div_mod (X-(12*Q+16)) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (X-(12*Q+16)) 4 ltac:(lia)) as M. set (c:=(X-(12*Q+16))/4) in *.
 assert (L0:lamT 0=68317413376) by reflexivity. fold c in Ge.
 pose proof (thr_up k 0 (gainAt (lamT 0) (4*t-1) (2*t)*lin3e547_product.startMass k) c K ltac:(lia) ltac:(change (4^Z.of_nat (PL k 1)) with X;lia) ltac:(clear - Ge Kn L0;revert Ge;generalize (gainAt (lamT 0) (4*t-1) (2*t)*lin3e547_product.startMass k);intros;rewrite L0;lia)) as Th. refine (proj2 (Z.mul_le_mono_pos_l _ _ _ (mm_pos 0)) (Z.le_trans _ _ _ Th (Z.eq_le_incl _ _ (eq_sym Id)))).
Qed.
Lemma low_date k i : (9<=k)%nat -> (i+5<=k)%nat -> (lin3xw3_top.Lk (k-5-i)<=lU k (rootM k) i)%nat.
Proof. intros K I. exact (lin3yb1_date.low_line k (rootM k) (lin3xy9_top.low_natural k ltac:(lia)) i I). Qed.
Theorem zero_lineU k : (9<=k)%nat -> forall i,(i+5<=k)%nat -> 16336*threshold k (S i)<=lG k i (lM k (rootM k) i) 0.
Proof.
 intro K. induction i as [|i IH];intro I;[exact (zero_two k ltac:(lia))|]. specialize (IH ltac:(lia)).
 change (lM k (rootM k) (S i)) with (thirdLength (lU k (rootM k) i)). pose proof (low_date k i K ltac:(lia)) as Lo. pose proof (lin3yb1_date.Lk_low (k-5-i)) as L49.
 apply up_line0;[lia|lia|]. destruct (proj1 (proj2 (lin3yb1_date.date_line k (rootM k) i))) as [E|E].
 - rewrite E. exact (Z.le_trans _ _ _ IH (lG_mono k i _ 0 _ _ ltac:(lia) ltac:(lia) (half_le _) (le_n _) ltac:(lia))).
 - apply over_mass. unfold lin3yb1_date.lOk. apply Z.leb_gt. exact E.
Qed.
Theorem cut_lineU k i : (9<=k)%nat -> (i+5<=k)%nat -> lOk k i (lU k (rootM k) i)=false.
Proof.
 intros K I. destruct (proj1 (proj2 (lin3yb1_date.date_line k (rootM k) i))) as [E|E].
 - apply mass_over. rewrite E. exact (Z.le_trans _ _ _ (zero_lineU k K i I) (lG_mono k i _ 0 _ _ ltac:(lia) ltac:(lia) (half_le _) (le_n _) ltac:(lia))).
 - unfold lin3yb1_date.lOk. apply Z.leb_gt. exact E.
Qed.
Theorem two_far k : (9<=k)%nat -> (lU k (rootM k) 0+5<=lM k (rootM k) 0)%nat.
Proof.
 intro K. pose proof (zero_two k ltac:(lia)) as Z0. pose proof (lin3xy9_top.dead_line k ltac:(lia)) as D. pose proof (lin3xw3_top.Lk_three (k-5) ltac:(lia)) as L3.
 change (lM k (rootM k) 0) with (S (rootM k)). set (M:=S (rootM k)) in *. clearbody M.
 pose proof (lin3xy1_near.gain_five (lamT 1) M lin3xy1_near.lam_one ltac:(lia)) as G.
 assert (H:lOk k 0 (M-5)=false).
 { apply mass_over. refine (Z.le_trans _ _ _ Z0 _). unfold lin3yb1_date.lG. apply Z.mul_le_mono_nonneg_r;[exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k 0 ltac:(lia)))|exact G]. }
 pose proof (lin3yb1_date.date_most k (rootM k) 0 _ H). lia.
Qed.
(* proof of lin3xy7_far.gain_split *)
Lemma gain_split l u : 3<=l -> gainAt l (S u) 0*(3^Z.of_nat (u/2)*l^Z.of_nat (u/2))<=l*gainAt l u (u/2)*l^Z.of_nat (u/2).
Proof.
 intro L. unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l,Nat.sub_0_r.
 set (h:=(u/2)%nat). assert (Hu:(h<=u)%nat) by (unfold h;apply Nat.Div0.div_le_upper_bound;lia).
 replace (Z.of_nat (S u)) with (Z.of_nat (u-h)+Z.of_nat h+1) by lia. rewrite !Z.pow_add_r,Z.pow_1_r by lia.
 assert (A:3^Z.of_nat h*l^Z.of_nat h<=(4*l-3)^Z.of_nat h) by (rewrite <-Z.pow_mul_l;apply Z.pow_le_mono_l;lia).
 assert (B0:0<=l^Z.of_nat (u-h)) by (apply Z.pow_nonneg;lia). assert (B1:0<=l^Z.of_nat h) by (apply Z.pow_nonneg;lia).
 assert (B2:0<=3^Z.of_nat h) by (apply Z.pow_nonneg;lia).
 assert (C:l*(l^Z.of_nat (u-h)*l^Z.of_nat h)*(3^Z.of_nat h*l^Z.of_nat h)<=l*(l^Z.of_nat (u-h)*l^Z.of_nat h)*((4*l-3)^Z.of_nat h))
   by (apply Z.mul_le_mono_nonneg_l;[nia|exact A]).
 nia.
Qed.

Lemma lam_pow_up i : lamT i<=2^(38*4^Z.of_nat i-2).
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. pose proof (lin3xw9_num.lam_up i) as U. pose proof (lin3w11_mass.lam_big i) as L. change (2^20) with 1048576 in L.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i) ltac:(lia) ltac:(lia)) as N. set (n:=4^Z.of_nat i) in *. clearbody n.
 replace (38*(4*n)-2) with ((38*n-2)*4+6) by lia. rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^6) with 64.
 pose proof (Z.pow_le_mono_l (lamT i) (2^(38*n-2)) 4 ltac:(lia)) as P. lia.
Qed.
Lemma three_two q : 0<=q -> 2^(3*q)<=3^(2*q).
Proof. intro Q. rewrite !Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. Qed.
Lemma lam_low : lamT 2<=lamT 3 /\ 55*lamT 3<3^1680. Proof. split;vm_compute;[discriminate|reflexivity]. Qed.
(* AN UNPAID ROW ONE DATE BEFORE ITS DEADLINE *)
Theorem near_bound k i : (9<=k)%nat -> (i+5<=k)%nat -> S (lU k (rootM k) i)=lM k (rootM k) i -> lP k i (lU k (rootM k) i)<tollL (lSz k i) -> 3^Z.of_nat (lU k (rootM k) i/2)<55*lamT (S i).
Proof.
 intros K I Nr Lo. pose proof (zero_lineU k K i I) as Z0. rewrite <-Nr in Z0. set (u:=lU k (rootM k) i) in *. clearbody u.
 pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20) with 1048576 in L. pose proof (gain_split (lamT (S i)) u ltac:(lia)) as Gs.
 pose proof (lin3w11_mass.massR_pos k i ltac:(lia)) as W. unfold lin3yb1_date.lP in Lo. apply lin3yb1_date.x_lt in Lo. unfold lin3e27_geo.vL in Lo. rewrite thr_split in Z0. unfold lin3yb1_date.lG in Z0,Lo.
 pose proof (lin3exv_rows.kap_small k (S i) ltac:(lia)) as Kp. destruct (ceil_big k i ltac:(lia)) as (C0 & _ & C5).
 pose proof (lin3w11_rows.size_ge k i ltac:(lia)) as P9. pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Tf. pose proof (lin3w11_rows.size_pow _ P9) as Pw.
 change (lSz k i) with (PL k (S (S i))) in *.
 assert (Xs:65536*4^Z.of_nat (PL k (S i))<=4^Z.of_nat (PL k (S (S i)))).
 { rewrite (lin3exv_rows.size_S k (S i)). assert (A:1<=4^Z.of_nat (PL k (S i))) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=4^Z.of_nat (PL k (S i))) in *. clearbody y.
   apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite <-(Z.pow_1_r y) at 1. apply Z.pow_le_mono_r;lia. }
 set (Y:=4^Z.of_nat (PL k (S i))) in *. set (X:=4^Z.of_nat (PL k (S (S i)))) in *. set (T:=tollL (PL k (S (S i)))) in *. assert (Q0:0<=Z.of_nat (PL k (S (S i)))) by lia. set (Q:=Z.of_nat (PL k (S (S i)))) in *.
 set (c:=lCeil k i+1) in *. assert (Tx:T+65*Y<=11*X) by lia. assert (X0:0<X) by lia.
 assert (H3:0<3^Z.of_nat (u/2)) by (apply Z.pow_pos_nonneg;lia). assert (Hl:0<lamT (S i)^Z.of_nat (u/2)) by (apply Z.pow_pos_nonneg;lia).
 clearbody X Y T Q c. revert L Gs W Lo Z0 Kp H3 Hl. generalize (lamT (S i)) (kapT k (S i)) (massR k i) (gainAt (lamT (S i)) (S u) 0) (gainAt (lamT (S i)) u (u/2)) (3^Z.of_nat (u/2)) (lamT (S i)^Z.of_nat (u/2)).
 clear - C5 C0 Tx X0. intros l kp w g0 g1 a b L Gs W Lo Z0 Kp H3 Hl.
 assert (S1:(g0*(a*b))*w<=(l*g1*b)*w) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (S2:(a*(g0*w))*b<=(l*(g1*w))*b) by (replace ((a*(g0*w))*b) with ((g0*(a*b))*w) by ring;replace ((l*(g1*w))*b) with ((l*g1*b)*w) by ring;exact S1).
 assert (S3:a*(g0*w)<=l*(g1*w)) by exact (proj2 (Z.mul_le_mono_pos_r _ _ b Hl) S2).
 assert (S4:a*(16336*((l-1)*c))<=a*(g0*w)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S5:l*(g1*w)<l*(16336*((l-1)*(11*X)))).
 { apply Z.mul_lt_mono_pos_l;[lia|]. assert (E:(l-1)*(T+65*Y)<=(l-1)*(11*X)) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
 assert (S6:(16336*(l-1))*(a*c)<(16336*(l-1))*(l*(11*X))) by (replace ((16336*(l-1))*(a*c)) with (a*(16336*((l-1)*c))) by ring;replace ((16336*(l-1))*(l*(11*X))) with (l*(16336*((l-1)*(11*X)))) by ring;lia).
 assert (S7:a*c<l*(11*X)) by exact (proj2 (Z.mul_lt_mono_pos_l (16336*(l-1)) _ _ ltac:(lia)) S6).
 assert (S8:a*X<=a*(5*c)) by (apply Z.mul_le_mono_nonneg_l;lia).
 apply (proj2 (Z.mul_lt_mono_pos_r X a (55*l) X0)). lia.
Qed.
Theorem near_rows k i : (9<=k)%nat -> (i+5<=k)%nat -> S (lU k (rootM k) i)=lM k (rootM k) i -> lP k i (lU k (rootM k) i)<tollL (lSz k i) -> (3<=i /\ k<=2*i+5)%nat.
Proof.
 intros K I Nr Lo. pose proof (near_bound k i K I Nr Lo) as B. pose proof (low_date k i K I) as Ld.
 assert (Dp:(3<=k-5-i)%nat).
 { destruct (Nat.le_gt_cases 3 (k-5-i)) as [G|G];[exact G|exfalso]. destruct (lin3xy9_top.top_line k K) as (A7 & B7 & A6 & B6 & A5 & B5).
   assert (H:i=(k-7)%nat \/ i=(k-6)%nat \/ i=(k-5)%nat) by lia. destruct H as [H|[H|H]];subst i;lia. }
 pose proof (lin3xw3_top.Lk_three _ Dp) as L3. set (u:=lU k (rootM k) i) in *.
 assert (I3:(3<=i)%nat).
 { destruct (Nat.le_gt_cases 3 i) as [G|G];[exact G|exfalso]. destruct i as [|i].
   - pose proof (two_far k K) as T. fold u in T. lia.
   - assert (Lm:lamT (S (S i))<=lamT 3) by (destruct (Nat.eq_dec i 0) as [->|E];[exact (proj1 lam_low)|replace i with 1%nat by lia;apply Z.le_refl]).
     assert (Pw:3^1680<=3^Z.of_nat (u/2)) by (apply Z.pow_le_mono_r;[lia|]; assert (1680<=u/2)%nat by (apply Nat.div_le_lower_bound;lia);lia).
     pose proof (proj2 lam_low) as L4. revert B Lm Pw L4. generalize (3^1680) (lamT 3) (lamT (S (S i))) (3^Z.of_nat (u/2)). clear. intros. lia. }
 split;[exact I3|]. destruct (Nat.le_gt_cases k (2*i+5)) as [G|G];[exact G|exfalso].
 (* date + 3 >= 52 4^(k-5-i) >= 208 4^i *)
 pose proof (lin3yb1_date.low_top k (rootM k) ltac:(destruct (lin3xy9_top.top_line k K) as (_ & _ & _ & _ & E & _);rewrite E;apply le_n) i I) as Lt. fold u in Lt. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as F4.
 assert (Pn:(4^S i<=4^(k-5-i))%nat) by (apply Nat.pow_le_mono_r;lia). rewrite Nat.pow_succ_r' in Pn.
 assert (Pz:Z.of_nat (4^i)=4^Z.of_nat i) by (rewrite Nat2Z.inj_pow;reflexivity).
 pose proof (lam_pow_up (S i)) as Lp. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Lp by lia. rewrite <-Pz in Lp. pose proof (Nat.pow_nonzero 4 i ltac:(discriminate)) as N1. 
 assert (N4:(64<=4^i)%nat) by (change 64%nat with (4^3)%nat;apply Nat.pow_le_mono_r;lia). set (N:=(4^i)%nat) in *.
 assert (Hh:(2*(52*N-1)<=u/2)%nat) by (apply Nat.div_le_lower_bound;lia).
 pose proof (three_two (52*Z.of_nat N-1) ltac:(lia)) as T32. pose proof (Z.pow_le_mono_r 3 (2*(52*Z.of_nat N-1)) (Z.of_nat (u/2)) ltac:(lia) ltac:(lia)) as P3.
 assert (P2:2^(38*(4*Z.of_nat N)-2+6)<=2^(3*(52*Z.of_nat N-1))) by (apply Z.pow_le_mono_r;lia). rewrite Z.pow_add_r in P2 by lia. change (2^6) with 64 in P2.
 assert (P0:0<=2^(38*(4*Z.of_nat N)-2)) by (apply Z.pow_nonneg;lia).
 clear - B Lp T32 P3 P2 P0. lia.
Qed.
(* THE NAMED GAP.  nearRow date deadline price toll: the words are the same for a row of pinch, fold, child and the line. *)
Definition nearRow (u D:nat) (p t:Z) : Prop := S u=D /\ p<t.
Definition GAP_near (k m:nat) : Prop := exists i,(3<=i)%nat /\ (i+5<=k)%nat /\ (k<=2*i+5)%nat /\ nearRow (lU k m i) (lM k m i) (lP k i (lU k m i)) (tollL (lSz k i)) /\ 3^Z.of_nat (lU k m i/2)<55*lamT (S i).
Definition nearAt (k m i:nat) : Prop := (3<=i)%nat /\ (k<=2*i+5)%nat /\ nearRow (lU k m i) (lM k m i) (lP k i (lU k m i)) (tollL (lSz k i)) /\ 3^Z.of_nat (lU k m i/2)<55*lamT (S i).
Lemma near_in k m i : (i+5<=k)%nat -> nearAt k m i -> GAP_near k m.
Proof. intros I (A & B & C & D). exists i. exact (conj A (conj I (conj B (conj C D)))). Qed.
Theorem near_split k i : (9<=k)%nat -> (i+5<=k)%nat -> (lU k (rootM k) i<lM k (rootM k) i<=lU k (rootM k) i+2)%nat -> lP k i (lU k (rootM k) i)<tollL (lSz k i) ->
 ((1<=i)%nat /\ lM k (rootM k) i=(lU k (rootM k) i+2)%nat) \/ nearAt k (rootM k) i.
Proof.
 intros K I D Lo. destruct (Nat.eq_dec (S (lU k (rootM k) i)) (lM k (rootM k) i)) as [E|E].
 - right. destruct (near_rows k i K I E Lo) as (A & B). exact (conj A (conj B (conj (conj E Lo) (near_bound k i K I E Lo)))).
 - left. split;[|lia]. destruct i as [|i];[pose proof (two_far k K);lia|lia].
Qed.
Lemma ap_toll k i : (7<=k)%nat -> AP (lSz k i)<tollL (lSz k i).
Proof.
 intro K. pose proof (lin3w11_rows.size_ge k i K) as P9. pose proof (lin3e38_lvl.regPL k (S (S i)) ltac:(lia)) as Rs. change (lSz k i) with (PL k (S (S i))).
 pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3h78_wide.ap_form _ Rs) as Af. pose proof (lin3w11_rows.size_pow _ P9) as Pw. lia.
Qed.
Theorem edge_split k i : (9<=k)%nat -> (i+5<=k)%nat -> lin3yb1_kind.row_edge k (rootM k) i -> ((1<=i)%nat /\ lM k (rootM k) i=(lU k (rootM k) i+2)%nat) \/ nearAt k (rootM k) i.
Proof. intros K I (A & B & C). apply (near_split k i K I);[lia|]. pose proof (ap_toll k i ltac:(lia)). lia. Qed.
Theorem rest_split k i : (9<=k)%nat -> (i+5<=k)%nat -> lin3yb1_kind.row_miss k (rootM k) i -> (lM k (rootM k) i<=lU k (rootM k) i+2)%nat -> ((1<=i)%nat /\ lM k (rootM k) i=(lU k (rootM k) i+2)%nat) \/ nearAt k (rootM k) i.
Proof. intros K I (A & _ & B) C. apply (near_split k i K I);[lia|exact B]. Qed.
