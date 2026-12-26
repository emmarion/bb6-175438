From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e223_cycle lin3e221_loop lin3e236_push lin3e369_depth lin3e25_body lin3r_rules lin3e368_opening lin3e374_dates lin3e236_fresh lin3e226_space lin3e375_size lin3e237_affine lin3e237_amount lin3e237_next lin3e238_guard lin3e377_exit lin3e377_return lin3e377_expose lin3e377_date lin3e377_bridge lin3e377_prices lin3e377_step lin3e256_join lin3e244_cap lin3e243_affine lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e378_visit lin3e378_bounds lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition launch n l R rs z v c :=
 let ka:=level n in let irr:=branch n in
 length rs=6 /\
 paired n irr (pairsB irr 8 0) (indexB irr 8 0) (waitB irr 8 0) l R rs z
    (shift3 ka 1 (seedBalance n)) (freshL [] v) c.
Lemma position n l R rs z v c :
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 2 4 in let i:=indexB irr 2 4 in let t:=waitB irr 2 4 in
 length rs=6 ->
 (p4 (exitSize n)<=Z.of_nat z)%Z ->
 synced ka (last rs 0%Z) (Z.of_nat (z-2)) ->
 balance3 ka (last rs 0%Z) (Z.of_nat (z-2))=shift3 ka 1 (seedBalance n) ->
 (15*shift3 ka 1 (seedBalance n)=signed3 ka (last rs 0%Z) (Z.of_nat (z-2)))%Z ->
 allows3 ka (shift3 ka 1 (seedBalance n)) ->
 aligned3 ka (shift3 ka 1 (seedBalance n)) (freshL [] v) ->
 TowerBoth n irr (fourMore (k+28)) (fourth nextEight (i+32)) (fourth twoExtra (t+8))
    l R (twoD ka 3 3) [freshL rs z;freshL [] v] c ->
 launch n l R rs z v c.
Proof.
 intros ka irr k i t Len Low Sync E Signed Guard Al (T & U & Row).
 assert (Eq:fourMore (k+28)=pairsB irr 8 0) by (unfold k;destruct irr;reflexivity).
 assert (I1:fourth nextEight (i+32)=indexB irr 8 0) by (unfold i;destruct irr;reflexivity).
 assert (T1:fourth twoExtra (t+8)=waitB irr 8 0) by (unfold t;destruct irr;reflexivity).
 rewrite Eq,I1,T1 in Row. rewrite I1,T1 in U.
 split;[exact Len|]. split;[intro X;rewrite X in Len;discriminate|].
 split;[exact Low|]. split;[exact Sync|]. split;[exact E|]. split;[exact Al|].
 split;[|exact (conj U Row)]. exact (ready_link ka 3 rs z _ (freshL [] v)
   ltac:(intro X;rewrite X in Len;discriminate) (proj1 U) (proj1 Al) Sync Signed Al
   (proj2 (proj2 (proj1 Guard)))).
Qed.
Theorem funded_launch n l y g r src :
 Fin r -> onReturn n l y g r src ->
 let '(v,b):=restartMap n y (farArg (branch n) (middleSize n) g) in
 exists R rs z dst, src -[tm]->+ dst /\
 launch n l R rs z v dst /\ atTwo n l r v b dst /\
 mk6 *> rearOut (branch n) (shape n) b r=den R 0inf.
Proof.
 intros F (xs & a & mid & L & Guard & P &
   Len & token & v & b & Rt & dst & Credit & (V & Low) & (Far & U) & Rear &
   _ & Sync & Eq & Signed & Q & Tower).
 rewrite (pair_exact n y g v b V Far).
 set (ka:=level n) in *. set (irr:=branch n) in *.
 rewrite L in Len.
 pose proof (seed_marked ka (shape n) v ltac:(unfold ka,level;lia) (shape_room n) Low) as A.
 destruct (install n irr _ _ _ l Rt _ _ v _ dst _
    (fin_out irr (shape n) b r F) Rear
    ltac:(intro Z;rewrite Z in Len;discriminate) A Guard Sync Signed Tower)
    as (R & Tail & Both).
 exists R. eexists. exists (N.to_nat token),dst. split;[exact (progress_trans _ _ _ _ P Q)|].
 split;[exact (position n l R _ _ v dst Len (reenter3 n token Credit) Sync Eq Signed Guard
   (conj A (proj1 Guard)) Both)|].
 split;[|exact Tail]. split;[exact (conj Low U)|].
 exists R. split;[exact Tail|]. exact (date_two n l R v dst _ _ Len Both).
Qed.
