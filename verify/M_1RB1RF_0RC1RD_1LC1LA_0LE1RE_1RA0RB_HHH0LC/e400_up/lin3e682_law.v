From L3 Require lin3e221_loop lin3e38_lvl lin3e39_inst lin3e41_tow lin3e627_cost lin3e632_row lin3e653_site lin3e655_edge lin3e655_law lin3e682_front lin3e682_match lin3e682_model lin3e682_site lin3e91_chain.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e38_lvl lin3e39_inst.
Local Open Scope nat_scope.
Local Opaque PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lamT kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e682_model lin3e41_tow lin3e653_site.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e566_law.thirdValue lin3e584_plan.amount lin3e584_row.profile lin3e634_seed.next_input lin3e437_six.secondD lin3e653_find.limitAt lin3e653_find.lostAt.
From L3 Require Import lin3e682_site.
Local Open Scope nat_scope.
Local Opaque liftCash dueAge point readingSite firstCash lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
From Coq Require Import String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e91_chain lin3e221_loop lin3e627_cost lin3e632_row lin3e655_edge lin3e655_law lin3e682_front lin3e682_match.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque exactRow lin3e606_gate.LevelInv lin3e605_dispatch.inRange firstLoss failsPrice lastTail selected cutoff.
Theorem number_selector k :
 7<=k -> cutoff k=readingSite (selected k).
Proof. intro K. rewrite cutoff_front by exact K. exact (cutoff_back k K). Qed.
Definition atCutoff n (y:nat*nat*nat*nat) dst :=
 let '(i,u,j,Q):=y in let k:=level n in
 exists d r R G a b t, dP d=PL k (S i) /\ dlam d=lamT i /\
 failsPrice d r u /\ firstLoss d r u j /\ lastTail k (k-7) R /\
 exactRow n (Fb1R (S n)) Q i d r u j G a b t R dst.
Local Transparent readingSite.
Lemma exact_site n dst : 7<=level n -> located n dst ->
 atCutoff n (cutoff (level n)) dst.
Proof.
 intros K (R & T & P & L & _ & F & _ & J & G & a & b & t & E).
 rewrite number_selector by exact K. unfold readingSite,atCutoff.
 exists (row (selected (level n))),(initial (selected (level n))),R. exists G. exists a. exists b. exists t.
 exact (conj P (conj L (conj F (conj J (conj T E))))).
Qed.
