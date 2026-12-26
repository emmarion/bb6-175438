From L3 Require lin3d25_comp.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d27_death lin3e35_kap lin3e96_ind lin3e17_any lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e197_turn lin3e197_bounds lin3e197_dash lin3e197_span lin3e91_chain lin3e197_guard.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition credit m :=
 let p := P0K (S (S m)+2) in
 thrD m + 3*p4 (S (wide p)).
Lemma toll_ceiling p G : permit p G -> toll p G <= 3*p4 (S (wide p)).
Proof.
 intro T. destruct (child_path p G T) as (X & n & (L & E & _) & _).
 pose proof (Ew_ub X) as A. rewrite E,L,<-p4_eq in A.
 pose proof (first_scale (wide p) ltac:(unfold wide;lia)) as B.
 unfold gap1 in B. unfold toll. lia.
Qed.
Lemma credit_pay m a gd c :
 (c<=4)%nat -> credit m <= Z.of_N a ->
 let ka:=(S (S m)+2)%nat in let p:=P0K ka in
 Z.of_nat gd = gfar (S m) (Fb0of m a) - 4 - lin3d25_comp.Uout p - Kd p ->
 toll p (left_gap ka 0 c)<=Z.of_nat gd.
Proof.
 intros C A ka p D.
 pose proof (enabled ka 0 c ltac:(unfold ka;lia) ltac:(lia) C) as M.
 pose proof (toll_ceiling _ _ M) as B.
 pose proof (range0 m) as K. cbv zeta in K.
 unfold credit in A. fold ka p in A,K,B.
 pose proof (p4_Lp (wide p)).
 pose proof (regular_gap m a ltac:(lia)) as V. cbv zeta in V. fold ka p in V. lia.
Qed.
