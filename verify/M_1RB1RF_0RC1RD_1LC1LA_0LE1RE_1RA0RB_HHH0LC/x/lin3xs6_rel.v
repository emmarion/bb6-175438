(* lin3xs6_rel: THE RESERVE WITHOUT A CONSTANT BOUND (stage lin3xs6, question Q10 of work/explore/LOG.md).
   The tape laws carry a reserve r in `margin r X k h q b s` (zl s <= r (m - keep k X)); r grows by one or two per row, and lin3f10_guard.rOK asked r <= 2^30: that caps the level.
   Here the reserve is the fraction  nu r / dn r:  r itself up to K = 2^29, and K + 1 - 2^-(r-K) above.  It never passes 2^30, whatever r is (marginF_cap), so every law that only USES a
   margin holds for every r; and one change of row (r -> r+1) costs  Z.to_nat (r-K)  more cells of room (liftF_any), nothing at all while r <= K. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep lin3e714_reserve.
From L3 Require lin3f10_guard.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition dn (r:Z) : Z := 2^(Z.max 0 (r-536870912)).
Definition nu (r:Z) : Z := if r<=?536870912 then r else 536870913*dn r-1.
Definition marginF r X k h q b s := fits s (k,h,q,b) /\ exists m,Mg s m /\ dn r*zl s<=nu r*(m-keep k X).
Lemma dn_low r : r<=536870912 -> dn r=1.
Proof. intro H. unfold dn. rewrite Z.max_l by lia. reflexivity. Qed.
Lemma nu_low r : r<=536870912 -> nu r=r.
Proof. intro H. unfold nu. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. Qed.
Lemma dn_pos r : 1<=dn r.
Proof. unfold dn. apply (Z.pow_le_mono_r 2 0);lia. Qed.
Lemma dn_next r : 536870912<=r -> dn (r+1)=2*dn r.
Proof. intro H. unfold dn. rewrite !Z.max_r by lia. replace (r+1-536870912) with (Z.succ (r-536870912)) by lia. apply Z.pow_succ_r. lia. Qed.
Lemma nu_high r : 536870912<=r -> nu r=536870913*dn r-1.
Proof. intro H. unfold nu. destruct (Z.leb_spec r 536870912) as [L|L];[|reflexivity]. replace r with 536870912 by lia. reflexivity. Qed.
Lemma nu_next r : 536870912<=r -> nu (r+1)=2*nu r+1.
Proof. intro H. rewrite !nu_high,dn_next by lia. lia. Qed.
Lemma nu_range r : 1<=r -> dn r<=nu r<=1073741824*dn r.
Proof.
 intro R. destruct (Z.le_gt_cases r 536870912) as [H|H];[rewrite nu_low,dn_low by exact H;lia|]. rewrite nu_high by lia. pose proof (dn_pos r). lia.
Qed.
Lemma marginF_low r X k h q b s : r<=536870912 -> marginF r X k h q b s <-> margin r X k h q b s.
Proof.
 intro H. unfold marginF,margin. rewrite dn_low,nu_low by exact H. split;intros (F & m & M & B);(split;[exact F|]);exists m;(split;[exact M|lia]).
Qed.
Lemma keep_nn k X : 0<=X -> 0<=keep k X.
Proof. intro H. unfold keep. destruct (isV k);lia. Qed.
Lemma zl_pos s K : fits s K -> 2*p4 (qK K)<=zl s /\ 0<p4 (qK K).
Proof. intro F. rewrite (zl_fits _ _ F). split;[exact (zlK_ge K)|]. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma cut_pos r z M : 1<=r -> 0<z -> dn r*z<=nu r*M -> 0<M.
Proof.
 intros R Z0 B. pose proof (dn_pos r) as D. pose proof (nu_range r R) as N. destruct (Z.le_gt_cases M 0) as [L|L];[exfalso|exact L].
 assert (A1:0<dn r*z) by (apply Z.mul_pos_pos;lia). assert (A2:nu r*M<=0) by (apply Z.mul_nonneg_nonpos;lia). lia.
Qed.
Lemma cut_cap r z M : 1<=r -> 0<z -> dn r*z<=nu r*M -> z<=1073741824*M.
Proof.
 intros R Z0 B. pose proof (cut_pos r z M R Z0 B) as P. pose proof (dn_pos r) as D. pose proof (nu_range r R) as N.
 apply (Z.mul_le_mono_pos_l _ _ (dn r));[lia|]. refine (Z.le_trans _ _ _ B _). replace (dn r*(1073741824*M)) with (1073741824*dn r*M) by ring. apply Z.mul_le_mono_nonneg_r;lia.
Qed.
(* whatever the reserve, the margin is one with the old constant *)
Theorem marginF_cap r X k h q b s : 1<=r -> marginF r X k h q b s -> margin 1073741824 X k h q b s.
Proof.
 intros R (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. destruct (zl_pos _ _ F) as (Z1 & Z2). assert (Z3:0<zl s) by lia. exact (cut_cap r _ _ R Z3 B).
Qed.
(* one step at the same reserve: the form every law `margin r .. s -> exists d, .. /\ margin r .. d` ends with *)
Lemma lin a b r z z' M M' : 1<=r -> 0<a -> 0<=b -> a*z'=b*z -> b*M<=a*M' -> dn r*z<=nu r*M -> dn r*z'<=nu r*M'.
Proof.
 intros R A B E L H. pose proof (nu_range r R) as N. pose proof (dn_pos r) as D. apply (Z.mul_le_mono_pos_l _ _ a A).
 replace (a*(dn r*z')) with (b*(dn r*z)) by (replace (a*(dn r*z')) with (dn r*(a*z')) by ring;rewrite E;ring).
 refine (Z.le_trans _ (b*(nu r*M)) _ _ _);[apply Z.mul_le_mono_nonneg_l;lia|].
 replace (b*(nu r*M)) with (nu r*(b*M)) by ring. replace (a*(nu r*M')) with (nu r*(a*M')) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma nu_mono r r' : 1<=r<=r' -> nu r*dn r'<=nu r'*dn r.
Proof.
 intros (R & L). destruct (Z.le_gt_cases r' 536870912) as [H|H];[rewrite !nu_low,!dn_low by lia;lia|].
 pose proof (dn_pos r') as D'. pose proof (dn_pos r) as D. rewrite (nu_high r') by lia. destruct (Z.le_gt_cases r 536870912) as [G|G].
 - rewrite nu_low,(dn_low r) by lia. nia.
 - rewrite (nu_high r) by lia. assert (dn r<=dn r') by (unfold dn;apply Z.pow_le_mono_r;lia). lia.
Qed.
Lemma marginF_mono r r' X k h q b s : 1<=r<=r' -> marginF r X k h q b s -> marginF r' X k h q b s.
Proof.
 intros R (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. destruct (zl_pos _ _ F) as (Z1 & Z2). assert (Z3:0<zl s) by lia. pose proof (cut_pos r _ _ (proj1 R) Z3 B) as P.
 pose proof (dn_pos r) as D. pose proof (dn_pos r') as D'. apply (Z.mul_le_mono_pos_l _ _ (dn r));[lia|].
 replace (dn r*(dn r'*zl s)) with (dn r'*(dn r*zl s)) by ring. refine (Z.le_trans _ (dn r'*(nu r*(m-keep k X))) _ _ _);[apply Z.mul_le_mono_nonneg_l;lia|].
 replace (dn r'*(nu r*(m-keep k X))) with (nu r*dn r'*(m-keep k X)) by ring. replace (dn r*(nu r'*(m-keep k X))) with (nu r'*dn r*(m-keep k X)) by ring.
 apply Z.mul_le_mono_nonneg_r;[lia|exact (nu_mono r r' R)].
Qed.
(* the change of row, any reserve *)
Lemma lift_old r a w : 1<=r<=536870912 -> (a+34<=w)%nat -> r*(r+1)*(256*p4 a)<=2*p4 w.
Proof.
 intros R H. replace w with (a+(34+(w-(a+34))))%nat by lia. rewrite !p4_eq,!Nat2Z.inj_add,!Z.pow_add_r by lia. change (4^Z.of_nat 34) with 295147905179352825856.
 assert (A:0<4^Z.of_nat a) by (apply Z.pow_pos_nonneg;lia). assert (B:1<=4^Z.of_nat (w-(a+34))) by (apply (Z.pow_le_mono_r 4 0);lia).
 set (A0:=4^Z.of_nat a) in *. set (B0:=4^Z.of_nat (w-(a+34))) in *. clearbody A0 B0.
 assert (C:r*(r+1)<=536870912*536870913) by (apply Z.mul_le_mono_nonneg;lia).
 assert (D:r*(r+1)*(256*A0)<=536870912*536870913*(256*A0)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (E:A0*1<=A0*B0) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem liftF_any r X a k h q b s : 1<=r -> 0<=X -> (a+35+Z.to_nat (r-536870912)<=q)%nat -> marginF r X k h q b s -> marginF (r+1) (p4 a) k h q b s.
Proof.
 intros R X0 L H. destruct (Z.le_gt_cases (r+1) 536870912) as [G|G].
 - apply marginF_low;[exact G|]. apply marginF_low in H;[|lia].
   apply (lift_reserve r X (p4 a) k h q b s R X0);[rewrite p4_eq;apply Z.pow_nonneg;lia|exact (lift_old r a q ltac:(lia) ltac:(lia))|exact H].
 - destruct H as (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. destruct (zl_pos _ _ F) as (Z1 & Z2). cbn [qK] in Z1,Z2. assert (Z3:0<zl s) by lia.
   assert (R1:536870912<=r) by lia. pose proof (cut_cap r _ _ R Z3 B) as Cp. pose proof (keep_nn k X X0) as K0.
   rewrite nu_next,dn_next by exact R1. rewrite nu_high in * by exact R1. set (j:=Z.to_nat (r-536870912)) in *.
   assert (ED:dn r=2^Z.of_nat j) by (unfold dn,j;f_equal;lia). pose proof (dn_pos r) as D1.
   assert (DJ:dn r<=p4 j) by (rewrite ED,p4_eq;apply Z.pow_le_mono_l;lia).
   assert (Q:1180591620717411303424*(p4 a*p4 j)<=p4 q).
   { rewrite !p4_eq. change 1180591620717411303424 with (4^35). rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
   assert (A0:0<p4 a) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
   assert (Q2:p4 a*dn r<=p4 a*p4 j) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (KU:keep k (p4 a)<=256*p4 a) by (unfold keep;destruct (isV k);lia).
   set (D:=dn r) in *. set (Y:=p4 a) in *. set (T:=p4 q) in *. set (z:=zl s) in *. set (u:=keep k X) in *. set (v:=keep k Y) in *.
   assert (M0:T<=536870912*(m-u)) by lia. clearbody D Y T z u v.
   assert (S1:(2*(536870913*D-1)+1)*(256*Y)<=m) by nia.
   assert (S2:(2*(536870913*D-1)+1)*v<=(2*(536870913*D-1)+1)*(256*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (S3:0<=(2*(536870913*D-1))*u) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Theorem liftF_reserve r X Y k h q b s : 1<=r<536870912 -> 0<=X -> 0<=Y -> r*(r+1)*(256*Y)<=2*p4 q -> marginF r X k h q b s -> marginF (r+1) Y k h q b s.
Proof. intros R X0 Y0 L H. apply marginF_low;[lia|]. apply marginF_low in H;[|lia]. exact (lift_reserve r X Y k h q b s ltac:(lia) X0 Y0 L H). Qed.
Lemma boundsF r X k h q b s : 1<=r -> 64<=X -> (64<=q)%nat -> marginF r X k h q b s -> exists m,Mg s m /\ BQ q<=m /\ dn r*zl s<=nu r*(m-keep k X).
Proof.
 intros R A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B]. destruct (zl_pos _ _ F) as (Z1 & Z2). cbn [qK] in Z1,Z2. assert (Z3:0<zl s) by lia.
 pose proof (cut_cap r _ _ R Z3 B) as Cp. pose proof (keep_nn k X ltac:(lia)) as K0. pose proof (BQ_UU q Q) as V. unfold UU in V. change (2^32) with 4294967296 in V. pose proof (BQ_nn q). lia.
Qed.
Lemma boundsX r X k h q b s : 1<=r -> 64<=X -> BQ q<=X -> marginF r X k h q b s -> exists m,Mg s m /\ BQ q<=m /\ dn r*zl s<=nu r*(m-keep k X).
Proof.
 intros R A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B]. destruct (zl_pos _ _ F) as (Z1 & Z2). assert (Z3:0<zl s) by lia.
 pose proof (cut_pos r _ _ R Z3 B) as Cp. unfold keep in Cp. destruct (isV k);lia.
Qed.
(* closing tactic of a step at the same reserve: the length law T and the old margin D give the new one *)
Ltac resx a b :=
 match goal with D:dn ?r*?z<=nu ?r*?M |- dn ?r*?z'<=nu ?r*?M' => refine (lin a b r z z' M M' _ _ _ _ _ D);[lia|lia|lia|lia|first [lia|Z.to_euclidean_division_equations;lia]] end.
Ltac resc := first [resx 1 1|resx 1 2|resx 1 4|resx 1 8|resx 2 1|resx 1 16|resx 1 32|resx 1 64|resx 1 128].
Lemma marker_marginF r X z t m g : 1<=r -> 64<=X -> g<=64*X -> 2*t=8*z -> dn r*z<=nu r*(m-32*X) -> dn r*t<=nu r*(4*m-g-28-32*X).
Proof. intros R A G E B. refine (lin 2 8 r z t _ _ R _ _ E _ B);lia. Qed.
Lemma end_marginF r X z t m g c u : 1<=r -> 64<=X -> g<=64*X -> u<=256*X -> 32<=c -> 2*t=2*c*z -> dn r*z<=nu r*(m-32*X) -> dn r*t<=nu r*(c*m-g-256-u).
Proof. intros R A G U C E B. refine (lin 1 c r z t _ _ R _ _ _ _ B);nia. Qed.
Lemma lift_rel r a w : 1<=r -> (a+34+Z.to_nat (r-536870912)<=w)%nat -> r*(r+1)*(256*p4 a)<=2*p4 w.
Proof.
 intros R H. destruct (Z.le_gt_cases r 536870912) as [S|S];[apply lift_old;lia|].
 set (e:=Z.to_nat (r-536870912)) in *. assert (E:r=536870912+Z.of_nat e) by lia. clearbody e. subst r.
 assert (Q:(Z.of_nat e+1)*(Z.of_nat e+2)<=2*4^Z.of_nat e).
 { clear. induction e as [|n IH];[cbn;lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. nia. }
 replace w with (a+(34+(e+(w-(a+34+e)))))%nat by lia. rewrite !p4_eq,!Nat2Z.inj_add,!Z.pow_add_r by lia. change (4^Z.of_nat 34) with 295147905179352825856.
 assert (A:0<4^Z.of_nat a) by (apply Z.pow_pos_nonneg;lia). assert (B:1<=4^Z.of_nat (w-(a+34+e))) by (apply (Z.pow_le_mono_r 4 0);lia). assert (T0:1<=4^Z.of_nat e) by (apply (Z.pow_le_mono_r 4 0);lia).
 set (A0:=4^Z.of_nat a) in *. set (B0:=4^Z.of_nat (w-(a+34+e))) in *. set (T:=4^Z.of_nat e) in *. set (u:=Z.of_nat e) in *. assert (U:0<=u) by (unfold u;lia). clearbody A0 B0 T u.
 assert (C:(536870912+u)*(536870912+u+1)<=288230376688582656*(2*T)).
 { refine (Z.le_trans _ (288230376688582656*((u+1)*(u+2))) _ _ _);[|lia]. assert (0<=u*u) by (apply Z.mul_nonneg_nonneg;assumption). ring_simplify. lia. }
 assert (TB:T<=T*B0) by (rewrite <-(Z.mul_1_r T) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (D:(536870912+u)*(536870912+u+1)*256<=590295810358705651712*(T*B0)) by lia.
 replace ((536870912+u)*(536870912+u+1)*(256*A0)) with (A0*((536870912+u)*(536870912+u+1)*256)) by ring.
 replace (2*(A0*(295147905179352825856*(T*B0)))) with (A0*(590295810358705651712*(T*B0))) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
(* the premise of one change of row: Y = 4^a with a + 35 + (r - K) cells of room, or (small reserves) the old product inequality *)
Definition liftR (r Y:Z) (w:nat) : Prop := (exists a,Y=p4 a /\ (a+35+Z.to_nat (r-536870912)<=w)%nat) \/ (r<536870912 /\ 0<=Y /\ r*(r+1)*(256*Y)<=2*p4 w).
Theorem liftF_R r X Y k h q b s : 1<=r -> 0<=X -> 0<=Y -> liftR r Y q -> marginF r X k h q b s -> marginF (r+1) Y k h q b s.
Proof.
 intros R X0 Y0 [(a & -> & L)|(S & _ & L)] F;[exact (liftF_any r X a k h q b s R X0 L F)|exact (liftF_reserve r X Y k h q b s ltac:(lia) X0 Y0 L F)].
Qed.
Lemma liftR_ok r a w : 1<=r -> (a+34+Z.to_nat (r-536870911)<=w)%nat -> liftR r (p4 a) w.
Proof.
 intros R L. destruct (Z.lt_ge_cases r 536870912) as [S|S];[right|left;exists a;split;[reflexivity|lia]].
 split;[exact S|]. split;[rewrite p4_eq;apply Z.pow_nonneg;lia|apply lift_old;lia].
Qed.
