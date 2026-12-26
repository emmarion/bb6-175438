From L3 Require  lin3exg_edge lin3exf_size lin3exf_root lin3exd_stop lin3e697_power lin3h78_wide lin3e695_law lin3e696_last lin3e670_initial lin3x05_case lin3x05_guard lin3w22_mid lin3ex7_c_w43_level lin3ex7_c_y03_num lin3y03_num lin3e772_index lin3e774_residue lin3w27_under lin3x05_one lin3e259_index.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e9_unit.
From L3 Require Import lin3w13_rootg lin3e227_upper.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exg_class (exploration).  THE ROOT DATE AND THE ROOT CLASS OF LEVEL k ARE EXACT INTEGER INEQUALITIES IN A = 2^p_k AND X = paired^a Y_k, FOR EVERY k >= 7 (lin3exg_edge.edge, no slack, no rounding).
     V = lam1 2^32 A, U = Ex X:  value at the top marker / 4^P = (1 | mu) U / V  to leading order.
     rwinx, rwinx_exists, rwinx_unique : exactly one (a, parity)
     date_of_window : rootDate k = 2a + parity
     class_iff      : rootP k r <-> rcellx r      (rootP = the hypothesis of the level step theorems on the root)
     root_law_half  : (exists r, rootP k r) <-> ~ rootNoLaw k,  TWO intervals: E1 (even date, 8 < x/4^P < 32/3) and O2 (odd date, 4 < x/4^P < 32/3)
     nolaw_values   : the same two gaps in the machine's own numbers (contact, AP, toll).
   High / Mid / Low abut exactly: the bands O3, O4 of lin3exf_root and its slivers E2, O1, O5 came from the tests, not from the laws. *)
Notation lam1 := 68317413375.
Notation mu := (muL lam2).
Notation paired := lin3e697_power.paired.
Notation XR := lin3exf_root.XR.
Notation Ex := lin3exg_edge.Ex.
Notation mid := lin3exf_root.mid.
Notation top := lin3exf_root.top.
Notation rootP := lin3ex7_c_y03_num.rootP.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3e38_fin.M2K due upperP vL capital lowD tollL rootDate.
Definition rwinx (ev:bool) (A X:Z) : Prop := if ev then lam1*2^32*A<4*Ex*X /\ 4*Ex*X<=lam2*(lam1*2^32*A) else 4*Ex*X<=lam1*2^32*A /\ lam1*2^32*A<4*mu*Ex*X.
Definition fstx (ev:bool) (A X:Z) : Prop := 32*(lam1*2^32*A)<3*mid ev*Ex*X \/ (ev=false /\ 8*(lam1*2^32*A)<mid ev*Ex*X).
Definition rcellx (ev:bool) (r:lin3y03_num.rootKind) (A X:Z) : Prop := match r with
 | lin3y03_num.First | lin3y03_num.FirstOdd => fstx ev A X
 | lin3y03_num.Extra => ~fstx ev A X /\ 32*(lam1*2^32*A)<3*top ev*Ex*X
 | lin3y03_num.Void => ev=true /\ top ev*Ex*X<=8*(lam1*2^32*A)
 | lin3y03_num.Low => ev=false /\ 15*top ev*Ex*X<=28*(lam1*2^32*A)
 | lin3y03_num.Mid => 28*(lam1*2^32*A)<15*top ev*Ex*X /\ top ev*Ex*X<=2*(lam1*2^32*A)
 | lin3y03_num.High => 2*(lam1*2^32*A)<top ev*Ex*X /\ top ev*Ex*X<=4*(lam1*2^32*A) end.
Definition rgapx (ev:bool) (A X:Z) : Prop := if ev
 then 8*(lam1*2^32*A)<Ex*X /\ 3*Ex*X<=32*(lam1*2^32*A)          (* E1: AP < x < toll at an even date: MISSING root, 0.415 bit *)
 else 4*(lam1*2^32*A)<mu*Ex*X /\ 3*mu*Ex*X<=32*(lam1*2^32*A).   (* O2: contact 15A/4^P over 240, x < toll at an odd date: occupied (x <= AP, contact over 240) or missing (AP < x), either value of C mod 4; 1.415 bit *)
Definition rootNoLaw (k:nat) : Prop := exists a ev,2<=a /\ rwinx ev (2^pK k) (XR k a) /\ rgapx ev (2^pK k) (XR k a).
Lemma lam_val : lam2=68317413376. Proof. reflexivity. Qed.
Lemma mu_val : mu=273269653501. Proof. reflexivity. Qed.
Lemma ex_val : Ex=lin3exg_edge.Ex. Proof. reflexivity. Qed.
Lemma ex_pos : 0<Ex. Proof. reflexivity. Qed.

(* ---- 1. cells and gaps, on numbers *)
Lemma split_disjointx ev r A X : 0<A -> 0<X -> rgapx ev A X -> ~rcellx ev r A X.
Proof.
 intros PA PX G H. unfold rgapx in G. unfold rcellx,fstx,mid,top in H. rewrite ?mu_val,?lam_val in *. pose proof ex_pos as E.
 assert (Upos:0<Ex*X) by (apply Z.mul_pos_pos;assumption). set (U:=Ex*X) in *.
 destruct ev,r;cbv iota in *;
 repeat match type of G with context [?c*Ex*X] => replace (c*Ex*X) with (c*U) in G by (unfold U;ring) end;
 repeat match type of H with context [?c*Ex*X] => replace (c*Ex*X) with (c*U) in H by (unfold U;ring) end;
 clearbody U;intuition (try discriminate;lia).
Qed.
Lemma split_coverx ev A X : 0<A -> 0<X -> (exists r,rcellx ev r A X) \/ rgapx ev A X.
Proof.
 intros PA PX. unfold rgapx. assert (Upos:0<Ex*X) by (apply Z.mul_pos_pos;[exact ex_pos|assumption]). set (U:=Ex*X) in *. set (V:=lam1*2^32*A). assert (Vp:0<V) by (unfold V;lia).
 destruct ev.
 - destruct (Z_le_gt_dec U (8*V)) as [H|H];[left;exists lin3y03_num.Void;split;[reflexivity|unfold top;fold V;replace (1*Ex*X) with U by (unfold U;ring);exact H]|].
   destruct (Z_le_gt_dec (3*U) (32*V)) as [H1|H1];[right;fold V;replace (3*Ex*X) with (3*U) by (unfold U;ring);lia|].
   left. exists lin3y03_num.First. left. unfold mid. fold V. replace (3*1*Ex*X) with (3*U) by (unfold U;ring). lia.
 - fold V. replace (mu*Ex*X) with (mu*U) by (unfold U;ring). replace (3*mu*Ex*X) with (3*mu*U) by (unfold U;ring).
   destruct (Z_le_gt_dec (15*mu*U) (28*V)) as [H1|H1];[left;exists lin3y03_num.Low;split;[reflexivity|unfold top;fold V;replace (15*mu*Ex*X) with (15*mu*U) by (unfold U;ring);exact H1]|].
   destruct (Z_le_gt_dec (mu*U) (2*V)) as [H2|H2];[left;exists lin3y03_num.Mid;unfold rcellx,top;fold V;replace (15*mu*Ex*X) with (15*mu*U) by (unfold U;ring);replace (mu*Ex*X) with (mu*U) by (unfold U;ring);lia|].
   destruct (Z_le_gt_dec (mu*U) (4*V)) as [H3|H3];[left;exists lin3y03_num.High;unfold rcellx,top;fold V;replace (mu*Ex*X) with (mu*U) by (unfold U;ring);lia|].
   destruct (Z_le_gt_dec (3*mu*U) (32*V)) as [H4|H4];[right;lia|].
   assert (D:fstx false A X \/ ~fstx false A X).
   { unfold fstx,mid. fold V. destruct (Z_le_gt_dec (3*lam2*Ex*X) (32*V)) as [G1|G1];[|left;left;lia]. destruct (Z_le_gt_dec (lam2*Ex*X) (8*V)) as [G2|G2];[right;intros [Q|[_ Q]];lia|left;right;split;[reflexivity|lia]]. }
   destruct D as [D|D];[left;exists lin3y03_num.First;exact D|]. left. exists lin3y03_num.Extra. split;[exact D|]. unfold top. fold V. replace (3*mu*Ex*X) with (3*mu*U) by (unfold U;ring). lia.
Qed.

(* ---- 2. the window: one (a, parity) *)
Lemma win_periodx ev A X : 0<A -> 0<X -> rwinx ev A X -> 4*Ex*X<=lam2*(lam1*2^32*A) /\ lam1*2^32*A<4*mu*Ex*X.
Proof.
 intros PA PX. unfold rwinx. assert (Upos:0<Ex*X) by (apply Z.mul_pos_pos;[exact ex_pos|assumption]). set (U:=Ex*X) in *. replace (4*mu*Ex*X) with (4*mu*U) by (unfold U;ring). replace (4*Ex*X) with (4*U) by (unfold U;ring).
 rewrite mu_val,lam_val. clearbody U. destruct ev;lia.
Qed.
Lemma a_range k a ev : (7<=k)%nat -> 0<=a -> rwinx ev (2^pK k) (XR k a) -> 20*Z.of_nat k+1000<=a /\ 16*a+18<=pK k.
Proof.
 intros K A0 R. pose proof (lin3exf_size.p_big k K) as Pb. assert (Ap:0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 pose proof (win_periodx _ _ _ Ap (lin3exf_root.xr_pos k a K A0) R) as (R1 & R2). clear R. unfold lin3exf_root.XR in *.
 pose proof (yq_pos k K) as Y. pose proof (lin3exf_size.y_small k) as Ys.
 assert (Pm:paired^a<=2^(74*a)) by (rewrite Z.pow_mul_r by lia;apply Z.pow_le_mono_l;vm_compute;split;discriminate).
 assert (Pl:2^(73*a)<=paired^a) by (rewrite Z.pow_mul_r by lia;apply Z.pow_le_mono_l;vm_compute;split;discriminate).
 assert (P0:0<2^(73*a)) by (apply Z.pow_pos_nonneg;lia).
 assert (Al:20*Z.of_nat k+1000<=a).
 { assert (H:2^pK k<2^(182+(74*a+(98+2*Z.of_nat k)))).
   { rewrite !(Z.pow_add_r 2) by lia. set (Q:=paired^a) in *. set (y:=Yq k 20 5) in *.
     assert (C:4*mu*Ex<2^182) by (vm_compute;reflexivity).
     assert (S3:Q*y<=2^(74*a)*(2^98*2^(2*Z.of_nat k))) by (rewrite <-Z.pow_add_r by lia;apply Z.mul_le_mono_nonneg;lia).
     assert (S4:4*mu*Ex*(Q*y)<=2^182*(Q*y)) by (apply Z.mul_le_mono_nonneg_r;[nia|lia]).
     assert (S5:2^182*(Q*y)<=2^182*(2^(74*a)*(2^98*2^(2*Z.of_nat k)))) by (apply Z.mul_le_mono_nonneg_l;[lia|exact S3]).
     lia. }
   apply Z.pow_lt_mono_r_iff in H;lia. }
 split;[exact Al|].
 assert (H:2^(73*a)<=2^(104+pK k)).
 { rewrite Z.pow_add_r by lia. set (Q:=paired^a) in *. set (y:=Yq k 20 5) in *. pose proof ex_pos as E.
   assert (Qy:Q<=Q*y) by (rewrite <-(Z.mul_1_r Q) at 1;apply Z.mul_le_mono_nonneg_l;lia). assert (S1:Q<=4*Ex*(Q*y)) by (assert (1*(Q*y)<=4*Ex*(Q*y)) by (apply Z.mul_le_mono_nonneg_r;lia);lia). assert (C:lam2*(lam1*2^32)<=2^104) by (vm_compute;discriminate).
   assert (S2:lam2*(lam1*2^32)*2^pK k<=2^104*2^pK k) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 apply Z.pow_le_mono_r_iff in H;lia.
Qed.
Theorem rwinx_unique k a b ev ev' : (7<=k)%nat -> 0<=a -> 0<=b -> rwinx ev (2^pK k) (XR k a) -> rwinx ev' (2^pK k) (XR k b) -> a=b /\ ev=ev'.
Proof.
 intros K A B W W'. pose proof (lin3exf_size.p_big k K) as Pb. assert (PA:0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 pose proof (lin3exf_root.xr_pos k a K A) as Xa. pose proof (lin3exf_root.xr_pos k b K B) as Xb. pose proof ex_pos as E.
 assert (Eq:a=b).
 { apply win_periodx in W;[|assumption..]. apply win_periodx in W';[|assumption..].
   assert (Go:forall X X',0<X -> 0<X' -> paired*X<=X' -> lam1*2^32*2^pK k<4*mu*Ex*X -> 4*Ex*X'<=lam2*(lam1*2^32*2^pK k) -> False).
   { intros X X' P P' M H1 H2. rewrite lin3exf_root.paired_val in M. assert (H3:4*Ex*(lam2*mu*X)<=4*Ex*X') by (apply Z.mul_le_mono_nonneg_l;[lia|exact M]).
     assert (H4:lam2*(lam1*2^32*2^pK k)<lam2*(4*mu*Ex*X)) by (apply Z.mul_lt_mono_pos_l;[reflexivity|exact H1]). lia. }
   destruct (Z.lt_trichotomy a b) as [L|[L|L]];[exfalso|exact L|exfalso].
   - exact (Go _ _ Xa Xb (lin3exf_root.xr_mono k a b K A L) (proj2 W) (proj1 W')).
   - exact (Go _ _ Xb Xa (lin3exf_root.xr_mono k b a K B L) (proj2 W') (proj1 W)). }
 subst b. split;[reflexivity|]. unfold rwinx in *. destruct ev,ev';[reflexivity|exfalso;lia|exfalso;lia|reflexivity].
Qed.
Theorem rwinx_exists k : (7<=k)%nat -> exists a ev,2<=a /\ rwinx ev (2^pK k) (XR k a).
Proof.
 intro K. pose proof (lin3exf_size.p_big k K) as Pb. set (A:=2^pK k). assert (PA:0<A) by (apply Z.pow_pos_nonneg;lia). pose proof ex_pos as E.
 set (f:=fun n:nat=>4*mu*Ex*XR k (Z.of_nat n)). set (B:=lam1*2^32*A).
 assert (Up:B<f (Z.to_nat (pK k))).
 { unfold f,B,A,lin3exf_root.XR. rewrite Z2Nat.id by lia. pose proof (yq_pos k K) as Y.
   assert (L1:2^pK k<=paired^pK k) by (apply Z.pow_le_mono_l;vm_compute;split;discriminate).
   assert (C:lam1*2^32<4*mu*Ex) by (vm_compute;reflexivity). set (Q:=paired^pK k) in *. set (y:=Yq k 20 5) in *. fold A in L1.
   assert (S1:lam1*2^32*A<4*mu*Ex*A) by (apply Z.mul_lt_mono_pos_r;assumption). assert (S2:A<=Q*y) by nia.
   assert (S3:4*mu*Ex*A<=4*mu*Ex*(Q*y)) by (apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact S2]). fold A. lia. }
 destruct (lin3exf_root.find_least f B _ Up) as (m & H1 & H2).
 assert (Mo:forall n,f n<=f (S n)).
 { intro n. unfold f. rewrite Nat2Z.inj_succ,<-Z.add_1_r,lin3exf_root.xr_succ by lia. pose proof (lin3exf_root.xr_pos k (Z.of_nat n) K ltac:(lia)).
   apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|]. assert (1<=paired) by (vm_compute;discriminate). nia. }
 assert (Lo:f 1%nat<=B).
 { unfold f,B,A,lin3exf_root.XR. change (Z.of_nat 1) with 1. rewrite Z.pow_1_r. pose proof (lin3exf_size.y_small k) as Ys. pose proof (yq_pos k K) as Y.
   assert (C:4*mu*Ex*paired<=2^258) by (vm_compute;discriminate).
   assert (S1:4*mu*Ex*paired*Yq k 20 5<=2^258*2^(98+2*Z.of_nat k)) by (apply Z.mul_le_mono_nonneg;[vm_compute;discriminate|exact C|lia|lia]).
   rewrite <-Z.pow_add_r in S1 by lia. assert (S2:2^(258+(98+2*Z.of_nat k))<=2^pK k) by (apply Z.pow_le_mono_r;lia).
   replace (4*mu*Ex*(paired*Yq k 20 5)) with (4*mu*Ex*paired*Yq k 20 5) by ring. fold A in S2 |- *. lia. }
 assert (M2:(2<=m)%nat).
 { destruct m as [|[|m]];[pose proof (Mo O);lia|lia|lia]. }
 destruct H2 as [H2|H2];[lia|]. replace (pred m) with (Z.to_nat (Z.of_nat m-1)) in H2 by lia. unfold f in H1,H2. rewrite Z2Nat.id in H2 by lia.
 pose proof (lin3exf_root.xr_succ k (Z.of_nat m-1) ltac:(lia)) as S. replace (Z.of_nat m-1+1) with (Z.of_nat m) in S by ring.
 exists (Z.of_nat m). destruct (Z_lt_ge_dec B (4*Ex*XR k (Z.of_nat m))) as [G|G].
 - exists true. split;[lia|]. unfold rwinx. split;[exact G|]. rewrite S,lin3exf_root.paired_val. fold A B.
   replace (4*Ex*(lam2*mu*XR k (Z.of_nat m-1))) with (lam2*(4*mu*Ex*XR k (Z.of_nat m-1))) by ring. apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact H2].
 - exists false. split;[lia|]. unfold rwinx. fold A B. lia.
Qed.

(* ---- 3. the date *)
Lemma m2_near k : Z.abs (4*lin3e38_fin.M2K k-1*4^Z.of_nat (upperP k))<=100*Z.of_nat (upperP k)+100.
Proof.
 rewrite m2_form. set (B:=4^Z.of_nat (upperP k)). set (p:=Z.of_nat (upperP k)). assert (0<=p) by (unfold p;lia). clearbody B p.
 pose proof (Z.div_mod (B-(12*p+16)) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (B-(12*p+16)) 4 ltac:(lia)). lia.
Qed.
Lemma limit_edge k C a L : (7<=k)%nat -> 0<=a -> 0<L -> increase C=paired^a*L -> 2*Z.of_nat k+300<=16*a -> 16*a+18<=pK k ->
 (rootLimit k C <-> 4*L*Ex*XR k a<=1*lam1*2^32*2^pK k).
Proof.
 intros K A L0 G R1 R2. assert (J:(lin3e259_index.markerAt 2 C<=C)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod_eq C 2). lia. }
 rewrite <-(lin3exg_edge.edge k C _ a L 4 1 (lin3e38_fin.M2K k) K J A L0 G ltac:(lia) ltac:(lia) R1 R2 (m2_near k)).
 rewrite (full_limit k C). destruct (bottom_ready k K) as [V _]. destruct V as (D & _).
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C _ D J) as E. rewrite cap_row,mass_row,lam_row in E.
 change (gainAt lam2 C (lin3e259_index.markerAt 2 C)) with (increase C) in E. rewrite <-E,limit_form. clear. lia.
Qed.
Theorem date_of_window k a ev : (7<=k)%nat -> 0<=a -> rwinx ev (2^pK k) (XR k a) -> rootDate k=Z.to_nat (2*a+(if ev then 0 else 1)).
Proof.
 intros K A W. destruct (a_range k a ev K A W) as (R1 & R2). set (n:=Z.to_nat a).
 pose proof (lin3e697_power.paid_pair n) as (I1 & I2). pose proof (lin3e697_power.paid_pair (n-1)) as (_ & I3).
 replace (Z.of_nat n) with a in I1,I2 by lia. replace (Z.of_nat (n-1)) with (a-1) in I3 by lia. unfold rwinx in W. destruct ev.
 - replace (Z.to_nat (2*a+0)) with (S (S (2*(n-1)))) by lia. apply (date_between k _ K).
   + rewrite (limit_edge k _ (a-1) mu K ltac:(lia) ltac:(reflexivity) I3 ltac:(lia) ltac:(lia)). destruct W as (_ & W).
     pose proof (lin3exf_root.xr_succ k (a-1) ltac:(lia)) as S. replace (a-1+1) with a in S by ring. rewrite S,lin3exf_root.paired_val in W.
     apply (Z.mul_le_mono_pos_l _ _ lam2 ltac:(reflexivity)). replace (lam2*(4*mu*Ex*XR k (a-1))) with (4*Ex*(lam2*mu*XR k (a-1))) by ring. replace (lam2*(1*lam1*2^32*2^pK k)) with (lam2*(lam1*2^32*2^pK k)) by ring. exact W.
   + replace (S (S (2*(n-1)))) with (2*n)%nat by lia. rewrite (limit_edge k _ a 1 K A ltac:(lia) ltac:(rewrite I1;ring) ltac:(lia) R2). destruct W as (W & _). lia.
 - replace (Z.to_nat (2*a+1)) with (S (2*n)) by lia. apply (date_between k _ K).
   + rewrite (limit_edge k _ a 1 K A ltac:(lia) ltac:(rewrite I1;ring) ltac:(lia) R2). destruct W as (W & _). lia.
   + rewrite (limit_edge k _ a mu K A ltac:(reflexivity) I2 ltac:(lia) R2). destruct W as (_ & W). lia.
Qed.

(* ---- 4. the class *)
Section Class.
Variables (k:nat) (a:Z) (ev:bool).
Hypotheses (K:(7<=k)%nat) (A0:0<=a) (W:rwinx ev (2^pK k) (XR k a)).
Local Notation C := (rootDate k).
Local Notation V := (lam1*2^32*2^pK k).
Local Notation X := (XR k a).
Local Notation P := (Z.of_nat (upperP k)).
Local Notation xt := (valueAt (lowD k 3) (due k 0%nat) C (lin3e259_index.markerAt 2 C)).
Local Notation xm := (valueAt (lowD k 3) (due k 0%nat) C (C/2)).
Lemma ranges : 20*Z.of_nat k+1000<=a /\ 16*a+18<=pK k. Proof. exact (a_range k a ev K A0 W). Qed.
Lemma c_form : C=if ev then (2*Z.to_nat a)%nat else S (2*Z.to_nat a).
Proof. rewrite (date_of_window k a ev K A0 W). destruct ev;lia. Qed.
Lemma c_even : (C mod 2=if ev then 0 else 1)%nat.
Proof. rewrite c_form. destruct ev;symmetry;[apply (Nat.mod_unique _ 2 (Z.to_nat a));lia|apply (Nat.mod_unique _ 2 (Z.to_nat a));lia]. Qed.
Lemma c_half : (C/2)%nat=Z.to_nat a.
Proof. rewrite c_form. destruct ev;symmetry;[apply (Nat.div_unique _ 2 _ 0);lia|apply (Nat.div_unique _ 2 _ 1);lia]. Qed.
Lemma top_pos : 0<top ev. Proof. destruct ev;reflexivity. Qed.
Lemma mid_pos : 0<mid ev. Proof. destruct ev;reflexivity. Qed.
Lemma gain_top : gainAt lam2 C (lin3e259_index.markerAt 2 C)=paired^a*top ev.
Proof.
 change (increase C=paired^a*top ev). pose proof (lin3e697_power.paid_pair (Z.to_nat a)) as (I1 & I2). rewrite Z2Nat.id in I1,I2 by exact A0. rewrite c_form. unfold top. destruct ev;[rewrite I1;ring|exact I2].
Qed.
Lemma gain_mid : gainAt lam2 C (C/2)=paired^a*mid ev.
Proof.
 rewrite c_half,c_form. unfold gainAt,mid. rewrite Z2Nat.id by exact A0. rewrite lin3exf_root.paired_val,Z.pow_mul_l. destruct ev.
 - replace (Z.of_nat (2*Z.to_nat a-Z.to_nat a)) with a by lia. ring.
 - replace (Z.of_nat (S (2*Z.to_nat a)-Z.to_nat a)) with (a+1) by lia. rewrite Z.pow_add_r,Z.pow_1_r by lia. ring.
Qed.
Lemma top_edge d n T : 1<=d<=2000 -> 1<=n<=2000 -> Z.abs (d*T-n*4^P)<=100*P+100 -> (xt<=T <-> d*top ev*Ex*X<=n*V).
Proof.
 intros D N H. destruct ranges as (R1 & R2). assert (J:(lin3e259_index.markerAt 2 C<=C)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod_eq C 2). lia. }
 rewrite (lin3exg_edge.edge k C _ a (top ev) d n T K J A0 top_pos gain_top D N ltac:(lia) R2 H). replace (n*lam1*2^32*2^pK k) with (n*V) by ring. reflexivity.
Qed.
Lemma mid_edge d n T : 1<=d<=2000 -> 1<=n<=2000 -> Z.abs (d*T-n*4^P)<=100*P+100 -> (xm<=T <-> d*mid ev*Ex*X<=n*V).
Proof.
 intros D N H. destruct ranges as (R1 & R2). assert (J:(C/2<=C)%nat) by (apply Nat.Div0.div_le_upper_bound;lia).
 rewrite (lin3exg_edge.edge k C _ a (mid ev) d n T K J A0 mid_pos gain_mid D N ltac:(lia) R2 H). replace (n*lam1*2^32*2^pK k) with (n*V) by ring. reflexivity.
Qed.
Lemma toll_near : Z.abs (3*(tollL (upperP k)-1)-32*4^P)<=100*P+100.
Proof. pose proof (lin3h78_wide.toll_form _ (reg_row k K)) as T. lia. Qed.
Lemma ap_near : Z.abs (1*AP (upperP k)-8*4^P)<=100*P+100.
Proof. pose proof (lin3h78_wide.ap_form _ (reg_row k K)) as T. lia. Qed.
Lemma toll_top : tollL (upperP k)<=xt <-> 32*V<3*top ev*Ex*X.
Proof. pose proof (top_edge 3 32 _ ltac:(lia) ltac:(lia) toll_near) as E. lia. Qed.
Lemma toll_mid : tollL (upperP k)<=xm <-> 32*V<3*mid ev*Ex*X.
Proof. pose proof (mid_edge 3 32 _ ltac:(lia) ltac:(lia) toll_near) as E. lia. Qed.
Lemma ap_top : xt<=AP (upperP k) <-> top ev*Ex*X<=8*V.
Proof. pose proof (top_edge 1 8 _ ltac:(lia) ltac:(lia) ap_near) as E. rewrite Z.mul_1_l in E. exact E. Qed.
Lemma ap_mid : xm<=AP (upperP k) <-> mid ev*Ex*X<=8*V.
Proof. pose proof (mid_edge 1 8 _ ltac:(lia) ltac:(lia) ap_near) as E. rewrite Z.mul_1_l in E. exact E. Qed.
(* the contact bands, A = 12 P + 16 + 4 x *)
Lemma band_low : 15*(12*P+16+4*xt)<=112*4^P <-> 15*top ev*Ex*X<=28*V.
Proof.
 set (T:=(112*4^P-15*(12*P+16))/60). pose proof (Z.div_mod (112*4^P-15*(12*P+16)) 60 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (112*4^P-15*(12*P+16)) 60 ltac:(lia)) as M. fold T in D.
 pose proof (top_edge 15 28 T ltac:(lia) ltac:(lia) ltac:(lia)) as E. rewrite <-E. lia.
Qed.
Lemma band_mid : 12*P+16+4*xt<8*4^P+3*P+12 <-> top ev*Ex*X<=2*V.
Proof.
 set (T:=(8*4^P-9*P-5)/4). pose proof (Z.div_mod (8*4^P-9*P-5) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (8*4^P-9*P-5) 4 ltac:(lia)) as M. fold T in D.
 pose proof (top_edge 1 2 T ltac:(lia) ltac:(lia) ltac:(lia)) as E. rewrite Z.mul_1_l in E. rewrite <-E. lia.
Qed.
Lemma band_high : 12*P+16+4*xt<=16*4^P <-> top ev*Ex*X<=4*V.
Proof.
 set (T:=(16*4^P-12*P-16)/4). pose proof (Z.div_mod (16*4^P-12*P-16) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (16*4^P-12*P-16) 4 ltac:(lia)) as M. fold T in D.
 pose proof (top_edge 1 4 T ltac:(lia) ltac:(lia) ltac:(lia)) as E. rewrite Z.mul_1_l in E. rewrite <-E. lia.
Qed.
Lemma first_iff : lin3e695_law.rootFirst k C <-> fstx ev (2^pK k) X.
Proof.
 assert (R:lin3e570_row.rowPrice (lowD k 3) (due k 0%nat) C=xm) by reflexivity.
 unfold lin3e695_law.rootFirst. cbv zeta. rewrite dp_row. change (lin3e504_hist.due k 0) with (due k 0%nat). rewrite R,c_even. unfold fstx. pose proof toll_mid as T. pose proof ap_mid as Q.
 destruct ev;split;intros [H|[H1 H]];try discriminate;first [left;lia|right;split;[reflexivity|lia]].
Qed.
Theorem class_at r : rootP k r <-> rcellx ev r (2^pK k) X.
Proof.
 unfold lin3ex7_c_y03_num.rootP. cbv zeta. destruct r;cbn [rcellx].
 - exact first_iff.
 - exact first_iff.
 - rewrite first_iff. unfold lin3e696_last.rootFull. cbv zeta. rewrite dp_row. change (lin3e504_hist.due k 0) with (due k 0%nat). rewrite toll_top. reflexivity.
 - unfold lin3e670_initial.rootEmpty. change (lin3e504_hist.due k 0) with (due k 0%nat). rewrite c_even,ap_top. destruct ev;intuition discriminate.
 - unfold lin3x05_case.lowBand. rewrite dp_row,c_even. change (lin3e772_index.chargeAt (upperP k) (lin3x05_guard.contact k)) with (12*P+16+4*xt). rewrite band_low. destruct ev;intuition discriminate.
 - unfold lin3w22_mid.midBand,lin3e774_residue.middle. rewrite dp_row. change (lin3e772_index.chargeAt (upperP k) (lin3x05_guard.contact k)) with (12*P+16+4*xt). change (lin3e774_residue.scale (upperP k)) with (4^P).
   rewrite band_mid. pose proof band_low. lia.
 - unfold lin3ex7_c_w43_level.highBand. cbv zeta. rewrite dp_row. change (lin3e772_index.chargeAt (upperP k) (lin3x05_guard.contact k)) with (12*P+16+4*xt).
   rewrite band_high. pose proof band_mid. lia.
Qed.
Theorem gap_values : rgapx ev (2^pK k) X <-> if ev then AP (upperP k)<xt<tollL (upperP k) else 16*4^P<12*P+16+4*xt /\ xt<tollL (upperP k).
Proof.
 pose proof toll_top as T. pose proof ap_top as Q. pose proof band_high as B. unfold rgapx. revert T Q B. unfold top. clear.
 destruct ev;intros;[replace (3*1*Ex*XR k a) with (3*Ex*XR k a) in T by ring;replace (1*Ex*XR k a) with (Ex*XR k a) in Q by ring|];lia.
Qed.
End Class.

(* ---- 5. for every k >= 7 *)
Theorem root_law_half k : (7<=k)%nat -> ((exists r,rootP k r) <-> ~rootNoLaw k).
Proof.
 intro K. pose proof (lin3exf_size.p_big k K) as Pb. assert (PA:0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 destruct (rwinx_exists k K) as (a & ev & A2 & W). pose proof (lin3exf_root.xr_pos k a K ltac:(lia)) as XP. split.
 - intros (r & H) (b & ev' & B2 & W' & G). destruct (rwinx_unique k a b ev ev' K ltac:(lia) ltac:(lia) W W') as (<- & <-).
   exact (split_disjointx ev r _ _ PA XP G (proj1 (class_at k a ev K ltac:(lia) W r) H)).
 - intro N. destruct (split_coverx ev _ _ PA XP) as [(r & H)|G];[exists r;exact (proj2 (class_at k a ev K ltac:(lia) W r) H)|].
   exfalso. apply N. exists a,ev. split;[exact A2|split;[exact W|exact G]].
Qed.
Theorem nolaw_values k : let C:=rootDate k in let x:=lin3x05_guard.contact k in let P:=upperP k in (7<=k)%nat ->
 (rootNoLaw k <-> (C mod 2=0)%nat /\ AP P<x<tollL P \/ (C mod 2=1)%nat /\ 16*4^Z.of_nat P<12*Z.of_nat P+16+4*x /\ x<tollL P).
Proof.
 intros C x P K. destruct (rwinx_exists k K) as (a & ev & A2 & W). pose proof (gap_values k a ev K ltac:(lia) W) as G. pose proof (c_even k a ev K ltac:(lia) W) as Ce. fold C in Ce.
 change (valueAt (lowD k 3) (due k 0%nat) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with x in G. fold P in G. split.
 - intros (b & ev' & B2 & W' & H). destruct (rwinx_unique k a b ev ev' K ltac:(lia) ltac:(lia) W W') as (<- & <-). apply G in H. rewrite Ce. destruct ev;[left|right];(split;[reflexivity|exact H]).
 - intro H. exists a,ev. split;[exact A2|split;[exact W|]]. apply G. rewrite Ce in H. destruct ev;destruct H as [(H1 & H)|(H1 & H)];try discriminate;exact H.
Qed.
