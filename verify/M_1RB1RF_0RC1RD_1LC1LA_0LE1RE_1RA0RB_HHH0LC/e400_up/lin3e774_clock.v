From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e774_residue.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition clock p x (t n:nat) T :=
 (t+n=p)%nat /\ scale t<=8*scale n-15*T /\
 (if Nat.eqb t 0 then T=x else
  exists m,1<=m /\ T+scale (S (S n))*m=scale t*x+2*scale (S n)).
Definition digits p h x :=
 (3*h+4<=p)%nat /\
 exists d z, x=d+z*scale (S (S h)) /\ marginSize p<d /\
 d+marginSize p<scale (S (S h)) /\ marginSize p<scale h.
Lemma first_clock p x : 15*x<8*scale p -> clock p x 0 p x.
Proof. intro H. unfold clock. change (scale 0) with 1. repeat split;lia. Qed.
Lemma next_clock p x t n T : clock p x t (S n) T ->
 clock p x (S t) n (4*T-2*scale (S n)).
Proof.
 intros (P & D & E). unfold clock. rewrite (scaleS n) in D. rewrite (scaleS t),(scaleS (S n)),(scaleS n).
 split;[lia|]. split;[lia|].
 destruct t as [|t].
 - change (scale 0) with 1. exists 1. change (T=x) in E. split;lia.
 - destruct E as (m & M & E). exists (16*m-7). split;[lia|].
   rewrite (scaleS (S (S n))), (scaleS (S n)), (scaleS n) in E. nia.
Qed.
Lemma clock_left p h x t n T : digits p h x -> clock p x t n T -> 0<=T ->
 (t<=n+1 /\ h+1<n)%nat.
Proof.
 intros [P _] [J [D _]] B.
 assert (K:(t<=n+1)%nat).
 { destruct (Nat.le_gt_cases t (n+1)) as [I|I];[assumption|].
   assert (H:scale (S (S n))<=scale t) by (unfold scale;apply Z.pow_le_mono_r;lia).
   rewrite !scaleS in H. pose proof (scale_pos n). lia. }
 lia.
Qed.
Lemma far_enough p h x t n T : digits p h x -> clock p x t n T ->
 (h<=n)%nat -> T<0 -> T< -marginSize p.
Proof.
 intros (P & d & z & E & D & B & R) (J & F & M) N Neg.
 assert (L:0<marginSize p) by (unfold marginSize;lia).
 assert (G:exists b,T=scale t*x+b*scale (S n)).
 { destruct t.
   - exists 0. change (scale 0) with 1. change (T=x) in M. lia.
   - destruct M as (m & _ & U). exists (2-4*m). rewrite (scaleS (S n)) in U. nia. }
 destruct G as [b G].
 destruct (Nat.lt_ge_cases t h) as [I|I].
 - destruct (scale_div (t+S (S h)) (S n) ltac:(lia)) as [v V].
   rewrite scale_add in V.
   assert (A:T=scale t*(d+(z+b*v)*scale (S (S h)))) by (rewrite G,E,V;ring).
   pose proof (scale_pos t) as Q. pose proof (scale_pos (S (S h))) as U.
   assert (Y:z+b*v<= -1).
   { destruct (Z_le_gt_dec (z+b*v) (-1));[lia|].
     assert (0<d+(z+b*v)*scale (S (S h))) by nia. nia. }
   assert (d+(z+b*v)*scale (S (S h))< -marginSize p) by nia. nia.
 - destruct (scale_div h t I) as [a A]. destruct (scale_div h (S n) ltac:(lia)) as [v V].
   assert (O:T=(a*x+b*v)*scale h) by (rewrite G,A,V;ring).
   destruct (Z_le_gt_dec (a*x+b*v) (-1));nia.
Qed.
