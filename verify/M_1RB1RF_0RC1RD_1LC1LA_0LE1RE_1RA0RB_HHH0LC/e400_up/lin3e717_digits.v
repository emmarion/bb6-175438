From L3 Require lin3e20_zone lin3e223_place lin3e257_measured lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e504_hist lin3e548_count lin3e549_bounds lin3e573_order lin3e641_early lin3e641_seed lin3e653_start lin3e665_align lin3e668_law lin3e669_origin lin3e671_law lin3e83_law lin3e9_inv.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e548_count lin3e549_bounds lin3e573_order lin3e641_early lin3e641_seed lin3e653_start lin3e665_align lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e93_sweep.p4 kap2K.
Definition clearanceExp k := (8*k+64)%nat.
Lemma age_growth a : (128+8*a<=bound_age (S (S (S a))))%nat.
Proof.
 induction a as [|a IH];[cbn;lia|].
 change (128+8*S a<=4*bound_age (S (S (S a)))+12)%nat. lia.
Qed.
Lemma room_digits k u j :
 (7<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat ->
 (j+clearanceExp k<=u /\ 2*clearanceExp k<=PbK k /\ clearanceExp k<=upperP k)%nat.
Proof.
 intros K A J.
 destruct (final_bounds k (rootDate k) K (root_date k K)) as [X L].
 pose proof (early_limit k (k-7) _ ltac:(lia) (computed_second k K)).
 pose proof (age_growth (k-7)).
 pose proof (psize k ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le (u+1) 2).
 unfold clearanceExp,callDate,upperP,Pnx,PbK,pK in *.
 unfold PK. lia.
Qed.
Lemma cash_digits k j a u :
 (7<=k)%nat -> (j+a<=u)%nat -> (2*a<=PbK k)%nat ->
 exists w,valueAt (lowD k 3) (due k 0%nat) u j-c2z k=w*4^Z.of_nat a.
Proof.
 intro K. revert u. induction a as [|a IH];intros u A B.
 - exists (valueAt (lowD k 3) (due k 0%nat) u j-c2z k). cbn [Z.of_nat]. ring.
 - destruct u as [|u];[lia|].
   destruct (IH u ltac:(lia) ltac:(lia)) as [w W].
   pose proof (hres2_J k a ltac:(lia) B) as E.
   apply Z.mod_divide in E;[|pose proof (mZ_pos a);lia].
   destruct E as [v V]. unfold mZ in V.
   rewrite aged_mark by (exact (proj1 (proj1 (bottom_ready k K)))||lia).
   change (exists t,lam2*valueAt (lowD k 3) (due k 0%nat) u j+kap2K k-c2z k=t*4^Z.of_nat (S a)).
   exists (17079353344*w+v).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in V |- * by lia.
   replace ((17079353344*w+v)*(4*4^Z.of_nat a)) with
     (68317413376*(w*4^Z.of_nat a)+v*(4*4^Z.of_nat a)) by ring.
   unfold lam2 in *. lia.
Qed.
Theorem root_digits k u j :
 (7<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat ->
 exists w,valueAt (lowD k 3) (due k 0%nat) u j-c2z k=w*4^Z.of_nat (clearanceExp k).
Proof.
 intros K U J. destruct (room_digits k u j K U J) as (A & B & _).
 exact (cash_digits _ _ _ _ K A B).
Qed.
