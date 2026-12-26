From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e36_res lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e36_resK lin3e216_room lin3e20_zone lin3e115_entry lin3e362_place lin3e361_train lin3e361_end lin3e361_zero lin3e361_join lin3e360_open lin3e359_return lin3e359_end lin3e362_room lin3e362_gate lin3e365_anchor lin3e363_early lin3e363_gap lin3e363_contact lin3e220_front lin3e220_merge lin3e213_pair lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stops12 ka a g b rho n l r :=
 let i:=i8K ka a in let w:=rear10 ka a g in
 let R:=WOv (sizeM ka) *> [S0]^^(remainE (PK ka) g b) *> r in
 4100<=w /\ paidM ka i 3 rho n /\ hit12 ka i w rho n l R.
Definition suffix12 m R h := mk6 *> trainE (next_size (P0K (S m+2))) h R.
Theorem anchor_merge m Fb R nn a v h c b g :
 let ka:=S m+2 in
 5<=i0K ka -> fitsK ka nn -> a+6<=nn -> i0K ka+a=6 ->
 can_enter ka a -> permit3 ka (i8K ka a) -> exceeds ka a ->
 anchored ka a v c b g ->
 let i:=i8K ka a in let w:=rear10 ka a g in
 let l:=from_index m Fb 12 in let r:=suffix12 m R h in
 exists rho n, stops12 ka a g b rho n l r /\
 stack8 m Fb R a g b h -[tm]->+
 mergedM ka l (kept ka i) w (WOv (sizeM ka) *> [S0]^^(remainE (PK ka) g b) *> r) rho n.
Proof.
 intros ka J F A I C Test E (B & _ & _ & G & P & _ & Z & _) i w l r.
 assert (H:3<=ka) by (unfold ka;lia).
 assert (I6:i6K ka a=8) by (unfold i6K;lia).
 assert (I8:i8K ka a=10) by (unfold i8K;lia).
 destruct (room10 ka a g b H C P Z) as (M & Price & Lo). fold w in Lo,Price.
 assert (W:4100<=w).
 { pose proof (compare_p4 6 (tailSize (PK ka)) ltac:(unfold tailSize;destruct P;lia)) as D.
   change (4096<=p4 (tailSize (PK ka)))%Z in D. lia. }
 destruct (merge_early ka nn a l w (frozen10 m R g b h)
   H F A (proj2 (proj2 C)) Test W) as (rho & n & T & Path).
 exists rho,n. split.
 - exact (conj W (conj T (contact12 ka a c g rho n _ _ H J C E B G P W T))).
 - assert (Y:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia).
   rewrite <-Y. rewrite (ready10 m Fb R a g b h I6).
   eapply progress_trans;[exact (place_two ka nn a _ _ _ _ H F ltac:(lia) C M Price)|].
   rewrite (before12 m Fb a I8). exact Path.
Qed.
