From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_clock lin3e223_place lin3e221_loop lin3e38_up lin3e236_turns lin3e229_test lin3e137_cnt lin3e368_origin lin3e25_body lin3e216_room lin3e36_res lin3r_rules lin3e368_opening lin3e236_deposit lin3e237_cycle lin3e377_date lin3e256_join lin3e243_affine lin3e243_range lin3e378_visit lin3e244_five lin3e237_affine lin3e246_stop lin3e242_step lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e381_forms lin3e381_walk lin3e381_reset lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paidRows n (P:nat -> side -> Prop) src l (_ _ _:N) :=
 exists y r, P y r /\ (p4 (shape n)<=Z.of_nat y)%Z /\ Fin r /\
 src=formRows (branch n) l y r.
Definition returnedRows n irr k i t m l r a (P:nat -> side -> Prop) src :=
 let ka:=level n in
 exists y tail R xs w dst,
 let st:=rowAgain ka r a y in
 P y tail /\ tailRows (branch n) tail=den R 0inf /\
 length xs=S (S m) /\ length (rsOf st)=2 /\ digit st=0 /\
 src -[tm]->+ dst /\
 paired n irr (fourMore k) (fourth nextEight i) (fourth twoExtra t) l R xs w
   (shift3 ka 5 r) st dst.
Theorem resume_rows n irr k i t m l r a P src :
 let ka:=level n in let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let left:=restAt ka irr (cntA (S n) irr) k l in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k j ->
 2*fourMore k<=cntA (S n) irr -> window ka j v 2 ->
 series3 ka r 7 -> (p4 (shape n)<=Z.of_nat a)%Z ->
 FourthState ka 0 0 i t m left r a 3 (paidRows n P src) ->
 returnedRows n irr k i t m l r a P src.
Proof.
 intros ka j v left I0 Id J W F Y
   (rs & y & Len & Ne & Ready & Sync & Pass & g & gf & p & x & Bs & rho & m0 &
    s & inc & h0 & hf & Us & rho' & m' & s' & inc' & E & C & L & T & M & Y0 &
    (Signed & D & Amount & S0a & Eq) & Z0 & L' & T' & M' & Y' & b & tail & Pay & Price & FinR & ->).
 set (st:=triple ka i t rs y) in *.
 set (rs':=after3 ka i t rs y).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne Ready)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (_ & Gate & Cap).
 destruct Ready as (_ & _ & _ & HA & Fit).
 set (a0:=deposit s m0 inc) in *.
 destruct (upper_again n r a b F Y Price) as (Al & Size).
 assert (Yb:2<=b).
 { pose proof (shape_room n) as H.
   pose proof (compare_p4 1 (shape n) ltac:(lia)) as G. change (4<=p4 (shape n))%Z in G.
   clear - G Price. lia. }
 destruct (rejoin_rows n irr k j v l st p x Bs a0 b tail (shift3 ka 4 r)
    (rsOf (both3 ka r a)) s (inc+m0)%N Us I0 Id J W HA Fit C L T L' T' eq_refl Yb Cap FinR)
   as (Count & R & dst & Rear & Walk & _ & Aligned' & Rel).
 assert (Len':length rs'=S (S m)) by
   (rewrite <-Len; exact (eq_trans Count (triple_length _ _ _ _ _))).
 assert (Ne':rs'<>[]) by (intro A;rewrite A in Len';discriminate).
 assert (B:Z.of_nat (N.to_nat a0-2)=(Z.of_N a0-2)%Z) by (unfold a0,deposit,bigToken;lia).
 assert (Sync':synced ka (last rs' 0%Z) (Z.of_nat (N.to_nat a0-2))) by (rewrite X,B;exact S0a).
 assert (Sig':(15*shift3 ka 5 r=signed3 ka (last rs' 0%Z) (Z.of_nat (N.to_nat a0-2)))%Z).
 { rewrite X,B. symmetry. exact (signed_step _ _ _ _ _ Sync Signed Amount). }
 exists b,tail,R,rs',(N.to_nat a0),dst.
 split;[exact Pay|]. split;[exact Rear|]. split;[exact Len'|]. split;[exact Size|].
 split;[reflexivity|]. split;[exact Walk|]. split;[exact Ne'|]. split;[exact Gate|].
 split;[exact Sync'|]. split;[rewrite X,B;exact (Eq Sync)|]. split;[exact Al|].
 split;[|exact (conj Aligned' Rel)].
 exact (ready_link ka 3 rs' _ _ _ Ne' (proj1 Aligned') (proj1 Al) Sync' Sig' Al
    (proj2 (proj2 (proj1 (F 5 ltac:(lia)))))).
Qed.
