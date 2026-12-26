From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e257_forget lin3e38_lvl lin3e39_inst lin3e41_tow lin3e551_read lin3e570_row lin3e584_row lin3e647_price lin3e653_find lin3e653_site lin3e783_service lin3e783_test lin3e784_bounds lin3e784_clock lin3e784_keep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e38_lvl lin3e39_inst lin3e41_tow lin3e221_loop lin3e570_row lin3e584_row lin3e647_price lin3e653_find lin3e653_site lin3e783_test lin3e783_service.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e653_start.horizonX lin3e653_start.horizonY limitAt rowFund lin3e583_block.routePaid lamT lin3e632_row.exactRow present.
From L3 Require Import lin3e784_clock lin3e257_forget lin3e551_read lin3e784_keep.
Local Open Scope nat_scope.
Local Opaque profile lin3e637_depth.deepState lin3e637_depth.finalPrice lin3e630_seed.fourFund lin3e634_seed.next_input rowPrice.
From L3 Require Import lin3e784_bounds.
Local Open Scope nat_scope.
Local Opaque update.
Lemma last_early start n k i r B m A D Q s :
 let d:=profile k i in let u:=limitAt d r m in
 k=level n -> S start<=i -> k=i+0+6 -> S D=3+i -> timedE start (S D) Q ->
 rowTerms k i r 0 B -> trackedE start n s D Q d r m A ->
 10<=m<=11 ->
 forall R w c, A R 10 w c -> present d r 10 w -> phaseR (visible w)=1 ->
 exists dst,c -[tm]->+ dst /\ pinnedE start n (update s (3+i) d r m u) R dst.
Proof.
 intros d u K0 I0 K Depth Time F [V Ret] [L U] R w c Start P Phase.
 pose proof (input_rules k i r 0 B 5 ltac:(lia) K F) as Rules.
 pose proof (covered_age k i 0 r B ltac:(lia) K F) as T.
 pose proof (limit_spec d r m) as Pay. fold u in Pay.
 pose proof (proj1 (cut_or_keep n D Q d r m A 5 10 u ltac:(lia) L T Rules V Pay)) as Lower.
 pose proof (proj1 Pay) as Upper.
 assert (P0:dP d=PL (level n) (S (S D))) by (rewrite Depth,<-K0;reflexivity).
 assert (L0:dlam d=lamT (S D)) by (rewrite Depth;reflexivity).
 pose proof (narrowE start n s D Q d r m A 5 u ltac:(lia) P0 L0 ltac:(lia) Time
   (conj V Ret) Rules Pay ltac:(lia) (proj1 T)) as Small.
 rewrite <-Depth.
 refine (pin_residualE start n _ d r A u 10 R w c (proj1 (proj1 (proj1 Small))) (proj2 Small)
    ltac:(lia) _ P ltac:(lia) Start).
 intros x X. exact (proj1 (proj2 (proj2 Rules)) x (proj2 (proj2 Pay) x (proj2 X))).
Qed.
