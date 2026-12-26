From L3 Require lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e566_weight lin3e570_row lin3e584_plan lin3e584_row lin3e630_seed lin3e634_seed lin3e653_find lin3e653_site lin3e682_model lin3e764_clock lin3e764_map lin3e781_fields lin3e781_input lin3e784_clock.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e566_weight lin3e653_find lin3e41_tow lin3e570_row lin3e584_plan lin3e584_row lin3e634_seed lin3e630_seed.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e653_site lin3e682_model.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lamT kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e764_map lin3e784_clock lin3e781_fields lin3e781_input.
Local Open Scope nat_scope.
Local Opaque profile amount firstCash lin3e653_start.horizonX dueAge.
Definition backCash k i r := ((r-kapT k i)/lamT i)%Z.
Definition nextCash k i := childStart (PL k (S i)) (lamT i) (kapT k i).
Definition pointE z k i r u :=
 (i,u,boundary_at (fits k i r u) (u/2),stampE z i u).
Definition readE z s := (tier s,age s,marker s,dateE z s).
Fixpoint shiftedRows z k b i r m last {struct b} :=
 let u:=dueAge k i r m in let s:=if u <? m then pointE z k i r u else last in
 match b with
 | 0=>s
 | S a=>shiftedRows z k a (S i) (nextCash k i r) ((u-9)/4) s
 end.
Fixpoint plainRows z k b i r m last {struct b} :=
 match b with
 | 0=>shiftedRows z k (k-7-z) i (backCash k i r) (S m) last
 | S a=>let u:=dueAge k i r m in let s:=if u <? m then pointZ z k i r u else last in
        plainRows z k a (S i) (liftZ z k i r) ((u-9)/4) s
 end.
Definition cutoffE k z :=
 let r:=firstCash k in let x:=dueAge k 1 r (allowance1 k) in
 plainRows z k (2+z) 2 (liftZ z k 1 r) ((x-9)/4) (pointZ z k 1 r x).
Local Opaque rowIn next_input prior.
Lemma unstep d x y :
 (2<=dlam d)%Z -> rowIn d x 1=y -> ((y-dkap d)/dlam d)%Z=x.
Proof.
 intros H E. change (dlam d*x+dkap d=y)%Z in E. rewrite <-E.
 rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
Lemma early_cash k z : 7<=k -> z+6<=k ->
 backCash k (4+z) (amount k (S z))=prior k z.
Proof.
 intros K L. pose proof (proj1 (predecessor k z K L)) as E.
 pose proof (unstep (profile k (S z)) (prior k z) (amount k (S z)) (lamT_ge (idx z)) E) as H.
 unfold backCash. replace (4+z) with (idx z) by reflexivity. exact H.
Qed.
Lemma phase_five k i r :
 let d:=profile k i in 7<=k ->
 fourFund d r 5 -> fourFund d r 9 ->
 nextCash k (3+i) r=next_input d r 5.
Proof.
 intros d K F G. unfold nextCash.
 rewrite <-(plain_lift i k (3+i) r ltac:(lia)).
 exact (paid_lift i k i r 5 K
    ltac:(unfold strideZ;rewrite (proj2 (Nat.eqb_neq i (S i)) ltac:(lia));reflexivity) F G).
Qed.
