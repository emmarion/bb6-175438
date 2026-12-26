From L3 Require lin3e229_hit lin3e267_law lin3e270_range lin3e272_residue lin3e41_tow lin3e42_fast lin3e550_first lin3e568_cut lin3e568_lead lin3e570_row lin3e579_speed lin3e581_gate lin3e581_paid lin3e581_range lin3e584_plan lin3e584_row lin3e585_age lin3e585_origin lin3e592_base lin3e592_limit lin3e597_cut lin3e622_first lin3e622_formula lin3e622_scan lin3e645_wide lin3e686_pay lin3e687_link lin3e9_inv.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e42_fast lin3e579_speed lin3e270_range lin3e272_residue lin3e267_law lin3e581_range lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e585_origin lin3e585_age lin3e570_row lin3e229_hit lin3e581_paid.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice lin3e570_ready.childClock profile amount hitY hitValue.
From L3 Require Import lin3e622_scan lin3e272_residue lin3e581_gate.
Local Transparent rowPrice.
From L3 Require Import lin3e622_first lin3e622_formula lin3e687_link lin3e686_pay lin3e645_wide lin3e592_limit lin3e592_base lin3e597_cut.
Local Open Scope nat_scope.
Lemma initial_accept k z :
 let d:=profile k z in let r:=amount k z in
 7<=k -> 1<=z -> z+6<=k ->
 (0<=initialHit d r)%Z -> accepts (dP d) (initialHit d r).
Proof.
 intros d r K W L X.
 pose proof (ready_all k z (k-6-z) K W ltac:(lia)) as (_ & V0 & Link).
 pose proof (proj1 (positive_row k z K ltac:(lia))) as D.
 destruct (le_dec (lock z 0) k) as [U|U].
 { assert (K0:60<=k) by (pose proof (base_room z 0);lia).
   destruct (first_price k ltac:(lia)) as (x & A & _).
   destruct (lin3e597_cut.regular_limit k x ltac:(lia) A) as (y & Y & _).
   assert (B:firstThird k x y) by
     (apply (strict_limit k x y ltac:(lia) A Y);pose proof (far_price k x K0 A);lia).
   rewrite (first_prices d r D) in X |- *.
   exact (adjacent_admts k x y z 0 _ K0 A B ltac:(lia) Link U X). }
 set (i:=rowIndex z) in *. set (j:=childH k i) in *.
 destruct (all_width k z K ltac:(lia)) as [H J].
 assert (Width:S j<=digits i).
 { pose proof (speed_room z) as A. unfold lock in U. change (speed (S (rowIndex z))*1<=k -> False) in U.
   unfold j,childH,span,digits,i. unfold rowIndex in *. lia. }
 assert (M:forall v,(rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v. apply (paid_residue k i (rowClass z) (span k i) 0 0 0 r v j ltac:(lia) H D V0).
   exact (Nat.le_trans _ _ _ Width (Nat.le_add_l _ _)). }
 assert (E:(initialHit d r mod mZ j=bill k i mod mZ j)%Z).
 { rewrite first_prices by exact D.
   rewrite <-hit_closed by exact (proj1 (regA_PL k (S (S i)) ltac:(lia))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (M 0) (M 1)). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (initialHit d r) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 exists j,j,0. rewrite <-Y. exact (bill_gate k i ltac:(lia) ltac:(unfold i,rowIndex;lia)).
Qed.
