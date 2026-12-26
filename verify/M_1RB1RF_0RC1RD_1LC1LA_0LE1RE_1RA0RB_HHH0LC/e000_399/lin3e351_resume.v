From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_relay lin3e236_turns lin3e237_affine.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e237_cycle lin3e242_step lin3e229_test lin3e243_place lin3e223_cycle lin3e228_loop lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop lin3e244_five lin3e245_fire lin3e236_back lin3e246_stop lin3e249_room lin3e247_train lin3e247_paid lin3m2_ahalf lin3e250_gaps lin3e38_up lin3e250_reset lin3e250_token lin3e236_push lin3e250_walk lin3e250_both lin3e236_deposit lin3e351_back lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem resume_track rearGap n N k i t m l r h a w v c j :
 let ka:=level n in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let e:=thrice twoExtra t in
 let z:=both3 ka r a in let d:=shift3 ka 4 r in
 let f:=size5 (fourthSize ka) (span4 n) in
 lin3e36_res.i0K ka+3<=2*b -> u+16=2*b+1 -> 2*fourMore b<=N ->
 window ka u e j -> 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 FourthState ka N k i t m l r a w (returning a rearGap f v c) ->
 exists R a' dst,
 WOv (final5 (v+f)) *> 0inf=den R 0inf /\
 (p4 (v+f)<=Z.of_N (a'-2) /\ Z.of_N a'<=64*p4 (v+f))%Z /\
 (Z.of_N a' mod 4=(Z.of_nat a+Z.of_nat rearGap+1) mod 4)%Z /\
 c -[tm]->+ dst /\
 Stack3 n N (fourMore b) (nextEight u) (twoExtra e) (S (S m)) l R r h 5
   (reset3 ka d (rsOf z) a') dst.
Proof.
 intros ka b u e z d f I J K W H F Y
   (rs & y & Len & Ne & Ready & Sync & Pass & g & gf & p & x & Bs & rho & m0 &
    s & inc & h0 & hf & Bs' & rho' & m' & s' & inc' & E & C & L & T & M & Y0 &
    (_ & D & _ & S0a & Eq) & Z0 & L' & T' & M' & Y' & a' & Ge & Price & Upper & Cong & ->).
 set (st:=triple ka i t rs y) in *.
 set (rs':=after3 ka i t rs y).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne Ready)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct Ready as (_ & _ & _ & HA & Fit).
 set (a0:=deposit s m0 inc) in *.
 destruct (both_aligned n r h a H F Y) as (Al & Size). fold ka d z in Al,Size.
 pose proof (series_cap ka r h 4 (rsOf z) F ltac:(lia)) as B.
 pose proof (deposit5_room n v a' Price) as U.
 pose proof (proj1 (reset3_ok ka d z a' ltac:(unfold ka,level;lia)
    Al B (F 5 ltac:(lia)) U)) as Next.
 destruct (suffix5 (final5 (v+f))) as (R & Rear).
 set (z':=reset3 ka d (rsOf z) a').
 pose proof (gaps_reset3 ka d (rsOf z) s (inc+m0)%N Bs' a' R L') as Gap.
 destruct (return5 n N b u e l st p x Bs a0 (runsZ (front3 ka) (zone3 ka z') R) j
    Bs' a' R _ I J K W HA Fit C L T T' Ge Gap Cap Rear) as
    (Len0 & _ & mid & dst & token & _ & Run & Walk & Loop0).
 rewrite as_fresh in Len0,Loop0.
 exists R,a',dst. split;[exact Rear|]. split;[exact (conj Price Upper)|].
 split;[exact Cong|]. split;[exact (progress_trans _ _ _ _ Run Walk)|].
 split;[exact F|]. split;[exact Next|].
 exists rs',a0. assert (Len':length rs'=S (S m)) by
   (rewrite <-Len; exact (eq_trans Len0 (triple_length _ _ _ _ _))).
 split;[exact Len'|]. split;[intro A;rewrite A in Len';discriminate|].
 split;[exact Gate|]. rewrite X.
 replace (Z.of_nat (N.to_nat a0-2)) with (Z.of_N a0-2)%Z by (unfold a0,deposit,bigToken;lia).
 exact (conj S0a (conj (Eq Sync) Loop0)).
Qed.
