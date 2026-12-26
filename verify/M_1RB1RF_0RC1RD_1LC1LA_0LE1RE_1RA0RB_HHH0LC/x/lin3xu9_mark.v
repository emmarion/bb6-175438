(* lin3xu9_mark: THE SIZES OF THE DROPPED MARKERS AND OF THE LAST STATE, over any residue (lin3xu9_cast's parameter).
   edge n T   : no marker absorbed yet, or the value is within one step below zero.
   drop_size  : before a further drop the register is at most of the size it started with.
   later_marks: every dropped marker lies in [6 L_(r-j) + 2, 6 L_p + 2 + 3 4^p] (the first one as given).
   last_small : at a short end 0 < -T <= 8 4^p and at least (p-3)/2 markers are left.  Register only. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3xt9_core lin3exk_contact lin3e775_law lin3e525_tick lin3e767_cross.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e772_index lin3e774_residue lin3e774_clock lin3e774_land lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3e775_walk lin3xu2_seed lin3xu2_seek lin3xu2_fall.
From L3 Require Import lin3e777_clock lin3xu2_fall lin3xu2_core lin3xu9_res.
From L3 Require Import lin3e774_switch lin3e28_merge lin3e35_cst lin3e17_abs lin3e15_psi lin3e775_short lin3e774_tail.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.

From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
From L3 Require Import lin3e774_switch lin3e35_hcr lin3e35_kap lin3e35_cst lin3e774_residue lin3e774_clock lin3e774_land lin3e775_drop lin3e775_base lin3e775_mark lin3e775_clock lin3e777_clock lin3xu2_seed.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death.
From L3 Require Import lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
From L3 Require Import lin3xu9_res lin3xu9_cast.

Definition edge p n T := (n=p \/ -2*scale (S n)<=T) /\ T mod 4=0.
Lemma scale_mod n : (1<=n)%nat -> scale n mod 4=0.
Proof. intro H. destruct n as [|n];[lia|]. rewrite scaleS,Z.mul_comm. apply Z.mod_mul. lia. Qed.
Lemma mod4_add a b : a mod 4=0 -> b mod 4=0 -> (a+2*b) mod 4=0.
Proof. intros A B. rewrite Z.add_mod,Z.mul_mod,A,B by lia. reflexivity. Qed.
Lemma scale_mono a b : (a<=b)%nat -> scale a<=scale b.
Proof. intro H. unfold scale. apply Z.pow_le_mono_r;lia. Qed.
Lemma seek_edge n : forall T v,T mod 4=0 -> let '(u,Y,_):=seek n T v in (u=n /\ Y=T \/ -2*scale (S u)<=Y) /\ ((1<=u)%nat -> Y mod 4=0).
Proof.
 induction n as [|n IH];intros T v M;cbn [seek];[split;[left;split;reflexivity|intros _;exact M]|].
 destruct (Z.ltb_spec T 0) as [N|A];[split;[left;split;reflexivity|intros _;exact M]|].
 destruct n as [|n].
 - cbn [seek]. split;[right;rewrite scaleS;change (scale 0) with 1;lia|lia].
 - assert (M1:(4*T-2*scale (S (S n))) mod 4=0) by (rewrite scaleS;replace (4*T-2*(4*scale (S n))) with ((T-2*scale (S n))*4) by ring;apply Z.mod_mul;lia).
   specialize (IH (4*T-2*scale (S (S n))) (v+3*T) M1).
   destruct (seek (S n) (4*T-2*scale (S (S n))) (v+3*T)) as [[u Y] w]. destruct IH as [[(E & F)|B] C].
   + split;[right;subst;lia|exact C].
   + exact (conj (or_intror B) C).
Qed.
(* copy of lin3xh4_merge.seek_size, so that this file stays off the lift *)
Lemma seek_sizeU n : forall T v, 15*T<8*scale n -> T mod 4=0 ->
 let '(u,Y,w):=seek n T v in ((1<=u)%nat -> Y mod 4=0) /\ v<=w<=v+3*scale n.
Proof.
 induction n as [|n IH];intros T v C M.
 - cbn [seek]. split;[lia|]. pose proof (scale_pos 0). lia.
 - cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
   + split;[intros _;exact M|]. pose proof (scale_pos (S n)). lia.
   + pose proof (scale_pos n) as S0. rewrite (scaleS n) in C |- *.
     specialize (IH (4*T-2*(4*scale n)) (v+3*T) ltac:(lia)
       ltac:(replace (4*T-2*(4*scale n)) with ((T-2*scale n)*4) by ring;apply Z.mod_mul;lia)).
     destruct (seek n (4*T-2*(4*scale n)) (v+3*T)) as [[u Y] w]. destruct IH as (I1 & I2). split;[exact I1|]. lia.
Qed.
Lemma drop_size p h s r n T v : (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 15*(s+2*scale (S r))<8*scale p -> (r+(p-n)<=p)%nat.
Proof.
 intros R0 H [[E|E] _] Top;[lia|]. unfold halted in H. destruct H as (L & [_ Tr] & N0 & _).
 destruct (Nat.le_gt_cases (r+(p-n)) p) as [Ok|Bad];[exact Ok|exfalso].
 destruct (Nat.le_gt_cases (r+(p-n)) n) as [B|B];[lia|].
 pose proof (scale_pos (p-n)) as St.
 assert (U:scale (p-n)*scale (S r)=scale (S (r+(p-n)))) by (rewrite <-scale_add;f_equal;lia).
 pose proof (scale_mono (S (S n)) (S (r+(p-n))) ltac:(lia)) as V. rewrite (scaleS (S n)) in V. rewrite (scaleS n) in E,V. pose proof (scale_pos n).
 assert (F:15*T-8*scale n<= -30*scale (S (r+(p-n)))).
 { rewrite Tr,<-U. replace (-30*(scale (p-n)*scale (S r))) with (scale (p-n)*(-30*scale (S r))) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 lia.
Qed.
Lemma label_mono a b : (a<=b)%nat -> 6*Z.of_N (LpN a)+2<=6*Z.of_N (LpN b)+2.
Proof. intro H. pose proof (LpN_Z a) as A. pose proof (LpN_Z b) as B. fold (scale (S a)) in A. fold (scale (S b)) in B. pose proof (scale_mono (S a) (S b) ltac:(lia)). lia. Qed.
Section Marks.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Lemma later_marks p h lo hi : (2<=h)%nat -> 6*Z.of_N (LpN p)+2+3*scale p<=hi -> forall j r s n T v,
 famAt Rq p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> 15*(s+raise r j)<8*scale p -> edge p n T ->
 lo<=6*Z.of_N (LpN (r-j))+2 -> lo<=v<=hi ->
 let '(ws,(q,u,Y,w)):=later j (r+(p-n)) n T v in
 Forall (fun m=>lo<=m<=hi) ws /\ lo<=w<=hi /\ edge p u Y.
Proof.
 intros H2 Hi. induction j as [|j IH];intros r s n T v Sd R0 St Top Ed Lo V;cbn [later].
 - exact (conj (Forall_nil _) (conj V Ed)).
 - cbn [raise] in Top. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (drop_size p h s r n T v ltac:(lia) St Ed ltac:(lia)) as Q.
   pose proof (next_dropG Rq HR p h s r n T v (fun c=>Sd c r ltac:(lia)) ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   destruct Ed as [Ed M4]. pose proof (scale_mod (S q) ltac:(lia)) as Ms.
   assert (M1:(T+2*scale (S q)) mod 4=0) by (apply mod4_add;assumption).
   pose proof (seek_edge n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) M1) as Se.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   assert (Slope:15*(T+2*scale (S q))<8*scale n).
   { destruct St as (Ln & Tr & _). destruct (Z_lt_le_dec (15*(T+2*scale (S q))) (8*scale n)) as [A|A];[exact A|exfalso].
     assert (U:scale (p-n)*(2*scale (S r))=2*scale (S q)) by (rewrite Z.mul_assoc,(Z.mul_comm _ 2),<-Z.mul_assoc,<-scale_add;do 2 f_equal;unfold q;lia).
     rewrite <-U in A. apply (track_slope _ _ _ _ _ _ Tr) in A. lia. }
   pose proof (seek_sizeU n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) Slope M1) as Sz.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 _]. destruct Sz as [_ Sz]. destruct Se as [Se Sm].
   assert (Un:(h<u0<=p)%nat) by (unfold halted in St1;tauto).
   assert (Ln:(n<=p)%nat) by (unfold halted in St;tauto).
   assert (Ed1:edge p u0 Y0).
   { split;[|apply Sm;lia]. destruct Se as [(E1 & E2)|B];[|right;exact B].
     destruct Ed as [E|E];[left;lia|right]. subst u0 Y0. pose proof (scale_pos (S q)). lia. }
   pose proof (label_mono q p Q) as L1. pose proof (label_mono (r-S j) q ltac:(unfold q;lia)) as L2. pose proof (scale_mono n p Ln) as S1.
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (famAt_up Rq p h s r Sd ltac:(lia)) ltac:(lia) St1 ltac:(lia) Ed1
     ltac:(replace (r-1-j)%nat with (r-S j)%nat by lia;exact Lo) ltac:(lia)).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;lia).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]]. destruct IH as (A & B & C).
   split;[constructor;[exact V|exact A]|]. exact (conj B C).
Qed.
End Marks.
Lemma last_small p h s r n T v : (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 8*scale p<=15*(s+2*scale (S r)) ->
 -T<=8*scale p /\ (p<=2*n+3)%nat.
Proof.
 intros R0 H [Ed _] Sl. unfold halted in H. destruct H as (L & Tr & N0 & _). pose proof (scale_mono n p (proj2 L)) as Mn.
 pose proof (scale_mono r p R0) as Mr. pose proof (scale_pos n) as N1. rewrite scaleS in Sl.
 destruct (Nat.eq_dec n p) as [E|E].
 - subst n. destruct Tr as [[_ [_ A]] _]. replace (p-p)%nat with O in A by lia. change (T=s) in A. split;lia.
 - destruct Ed as [Ed|Ed];[lia|]. rewrite scaleS in Ed. split;[lia|].
   pose proof (track_below _ _ _ _ _ Tr) as Bl. destruct Tr as [_ Tr]. pose proof (scale_pos (p-n)) as St.
   assert (F:scale (p-n)*1<=scale (p-n)*(8*scale p-15*s)) by (apply Z.mul_le_mono_nonneg_l;lia).
   replace (scale (p-n)*(8*scale p-15*s)) with (-(scale (p-n)*(15*s-8*scale p))) in F by ring. rewrite <-Tr in F.
   destruct (Nat.le_gt_cases (p-n) (n+3)) as [Ok|Bad];[lia|exfalso].
   pose proof (scale_mono (4+n) (p-n) ltac:(lia)) as V. rewrite scale_add in V. change (scale 4) with 256 in V. lia.
Qed.
