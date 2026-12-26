From L3 Require lin3e221_loop lin3e38_lvl lin3e39_inst lin3e41_tow lin3e584_row lin3e634_seed lin3e635_stream lin3e636_ports lin3e637_depth lin3e647_price lin3e648_wide lin3e653_find lin3e653_site lin3e655_pass lin3e783_service lin3e783_test lin3e784_bounds lin3e784_clock lin3e784_keep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e39_inst lin3e41_tow lin3e221_loop lin3e584_row lin3e634_seed lin3e635_stream lin3e636_ports lin3e637_depth lin3e647_price lin3e653_find lin3e653_site lin3e783_test lin3e783_service lin3e655_pass lin3e648_wide.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e653_start.horizonX lin3e653_start.horizonY limitAt lin3e570_row.rowFund lin3e583_block.routePaid lamT lin3e632_row.exactRow lin3e570_row.present.
From L3 Require Import lin3e784_clock lin3e784_keep.
Local Open Scope nat_scope.
Local Opaque profile deepState finalPrice lin3e630_seed.fourFund next_input lin3e570_row.rowPrice.
From L3 Require Import lin3e784_bounds.
Local Open Scope nat_scope.
Local Opaque update.
Theorem pass_early start n k b i r B m A D Q s :
 let d:=profile k i in let y:=next_input d r 5 in let u:=limitAt d r m in
 let j:=(u-5-4)/4 in
 k=level n -> S start<=i -> k=i+S b+6 -> S D=3+i -> timedE start (S D) Q ->
 rowTerms k i r (S b) B -> trackedE start n s D Q d r m A ->
 horizon (S b) 10<=m<=horizon (S b) 11 ->
 exists C,horizon b 10<=j<=horizon b 11 /\ rowTerms k (S i) y b C /\
 trackedE start n (update s (3+i) d r m u) (S D) (shiftedDate Q 5) (profile k (S i)) y j (shifted A d r 5).
Proof.
 intros d y u j K0 I0 K Depth Time F [V Ret] [L U].
 pose proof (input_rules k i r (S b) B 5 ltac:(lia) K F) as Rules.
 pose proof (covered_age k i (S b) r B ltac:(lia) K F) as T.
 pose proof (proj1 (proj2 (profiles k i ltac:(lia) ltac:(lia)))) as R.
 fold d in Rules,T,R. cbn [horizon] in L,U,T.
 destruct (next_cap n D Q d r (profile k (S i)) 5 m A (horizon b 10)
   R (profile_next _ _) ltac:(lia) eq_refl Rules T V L)
   as (v & J & M & Cl & G).
 assert (Eq:v=j) by exact (calculated_child _ _ _ _ _ Cl). subst v.
 pose proof (limit_spec d r m) as Pay. fold u in Pay.
 destruct Cl as (w & C & Bnd).
 assert (Eq:w=u) by exact (eq_sym (limit_eq _ _ _ _ C)). subst w.
 assert (P0:dP d=PL (level n) (S (S D))) by (rewrite Depth,<-K0;reflexivity).
 assert (L0:dlam d=lamT (S D)) by (rewrite Depth;reflexivity).
 pose proof (narrowE start n s D Q d r m A 5 u ltac:(lia) P0 L0 ltac:(lia) Time
   (conj V Ret) Rules Pay ltac:(unfold parent_age in Bnd;lia) (proj1 T)) as Small.
 destruct (step_terms k i r b B ltac:(lia) K F) as (Y & Next).
 exists Y. split;[unfold parent_age in M,U;lia|]. split;[exact Next|].
 rewrite <-Depth. split;[exact G|]. intros Rt t c (a & (Pr & Eq0 & _) & C0) _.
 refine (pin_residualE start n _ d r A u (parent_age 5 j) Rt a c (proj1 (proj1 (proj1 Small))) (proj2 Small)
    Bnd _ Pr ltac:(rewrite Eq0;change (0+(u-parent_age 5 j)<=3);lia) C0).
 intros x X. exact (proj1 (proj2 (proj2 Rules)) x (proj2 (proj2 Pay) x (proj2 X))).
Qed.
