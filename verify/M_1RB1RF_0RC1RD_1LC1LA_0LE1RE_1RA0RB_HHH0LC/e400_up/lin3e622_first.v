From L3 Require lin3e229_hit lin3e267_law lin3e270_range lin3e272_residue lin3e41_tow lin3e42_fast lin3e530_ledger lin3e570_row lin3e581_gate lin3e581_paid lin3e581_range lin3e584_plan lin3e584_row lin3e585_age lin3e616_small lin3e622_link lin3e622_scan lin3e93_sweep lin3e9_inv.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e42_fast lin3e270_range lin3e272_residue lin3e267_law lin3e581_range lin3e584_row lin3e584_plan lin3e93_sweep lin3e616_small lin3e585_age lin3e530_ledger lin3e570_row lin3e229_hit lin3e581_paid.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice lin3e570_ready.childClock profile amount hitY hitValue.
From L3 Require Import lin3e622_scan lin3e622_link lin3e272_residue lin3e581_gate.
Local Transparent rowPrice.
Lemma first_prices d r :
 LvD d -> initialHit d r=hitY (dP d) (rowPrice d r 0) (rowPrice d r 1) (rowPrice d r 2).
Proof.
 intro D. pose proof (proj1 (proj2 D)) as L.
 unfold initialHit,rowIn. rewrite <- (first_tagged _ _ r L 0),<- (first_tagged _ _ r L 1).
 reflexivity.
Qed.
Definition rootHit k := initialHit (profile k 1) (amount k 1).
Definition admtsHit k := accepts (dP (profile k 1)) (rootHit k).
Theorem child_hit k : 7<=k ->
 (0<=rootHit k /\ 4*rootHit k<=p4 (2*S (dP (profile k 1))+2))%Z.
Proof.
 intros K. destruct (first_three k K) as (_ & _ & B & F).
 exact (first_hit (profile k 1) (amount k 1) (regA_PL k 5 ltac:(lia)) B F).
Qed.
Local Transparent profile.
Theorem short_digits k :
 7<=k -> k<128 -> admtsHit k.
Proof.
 intros K U. pose proof (proj1 (child_hit k K)) as X.
 destruct (first_three k K) as (_ & V0 & _).
 set (i:=rowIndex 1) in *. set (j:=childH k i) in *.
 pose proof (young_ok k K) as D.
 destruct (young_width k K) as [H J].
 assert (L:forall v,(rowPrice (profile k 1) (amount k 1) v mod mZ j=residue k j i)%Z).
 { intros v. apply (paid_residue k i (rowClass 1) (span k i) 0 0 0 (amount k 1) v j ltac:(lia) H D V0).
   change (S j<=128*(v-v/2)+377). unfold j,i,childH,span,rowIndex. lia. }
 assert (E:(rootHit k mod mZ j=bill k i mod mZ j)%Z).
 { unfold rootHit. rewrite first_prices by exact D.
   rewrite <-hit_closed by exact (proj1 (regA_PL k 5 ltac:(lia))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (L 0) (L 1)). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (rootHit k) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 exists j,j,0. rewrite <-Y. exact (bill_gate k i ltac:(lia) ltac:(unfold i,rowIndex;lia)).
Qed.
