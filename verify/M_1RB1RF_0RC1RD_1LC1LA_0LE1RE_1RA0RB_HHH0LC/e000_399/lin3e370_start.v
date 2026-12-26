From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e137_cnt lin3e222_child lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place lin3e223_token lin3e223_lower lin3e223_return lin3e223_cycle lin3e224_rear lin3e227_relay lin3e368_origin lin3e369_cycle lin3e369_relay lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition raised n irr k i t l g r s m :=
 let ka:=level n in
 ascent ka (restAt ka irr (cntA (S n) irr) k l)
   (blocks ka (i+6) (twoExtra t)) s m g r.
Theorem seed_relay n irr k nn i t l r s m g z :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t s m ->
 upperP ka+5<=z -> (p4 z<=2*Z.of_nat (afterChild ka g))%Z ->
 let y:=upperRemainder ka s g in
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 exists dst, raised n irr k i t l g r s m -[tm]->+ dst /\
 RelayAt n irr (fourMore k) i t l (nextRear ka y r) dst.
Proof.
 intros ka b j d I L J F Y A T C Scale Enough y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (E1:i4K ka b=i+6) by (unfold i4K,b,pairBase;lia).
 assert (E2:i6K ka b=j) by (unfold i6K,b,pairBase,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) d).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=d) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,pairBase;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (i+6) by (unfold i6K,b,pairBase;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 set (N:=cntA (S n) irr) in *.
 destruct (place_upper ka (restAt ka irr N k l) (blocks ka (i+6) d) s m g r z
     K (proj1 C) Scale Enough) as (B & Charge & P).
 split;[exact (conj B Charge)|].
 assert (M:enables ka (i6K ka b) d) by (rewrite E2;exact (proj1 (proj1 T))).
 destruct (lower_placement ka nn b d _ y (restAt ka irr N (S k) l) r K F ltac:(lia) E3 M U)
    as (V & mid & Q & State).
 rewrite E1 in Q. rewrite E2 in V,State.
 assert (I0:i0K ka+2<=firstIndex irr k) by lia.
 assert (J0:2*S k<=N) by (unfold fourMore in J;lia).
 pose proof (pack n irr k _ _ l _ _ I0 J0 State) as Inv.
 assert (Size:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 assert (E:j=firstIndex irr k) by exact L.
 pose proof T as T0. rewrite E in T0.
 destruct (finish_at n irr k nn d _ l _ mid (upperP ka) I0 J F Y T0 Size V Inv)
   as (_ & _ & u & x & C' & Run).
 rewrite <-E in C',Run.
 eexists. split.
 { unfold raised. fold ka N d. rewrite (split_at _ _ _ _ _ I0 J0) in P |- *.
   exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Run)). }
 unfold RelayAt. cbv zeta. fold ka j d.
 split;[unfold fourMore,firstIndex in *;lia|]. split;[exact J|].
 split;[unfold relayIndex,fourMore,firstIndex in *;lia|].
 split;[exact A|]. split;[exact T|]. exists s,m,u,x. exact (conj C (conj C' eq_refl)).
Qed.
