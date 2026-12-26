From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e203_ret lin3e221_loop lin3e236_fresh lin3e237_amount lin3e241_size lin3e243_affine lin3e243_range lin3e245_fire lin3e245_window lin3e252_class lin3e253_transfer lin3e255_run lin3e256_join lin3e257_budget lin3e25_body lin3e368_opening lin3e372_entry lin3e374_dates lin3e378_bounds lin3e378_visit lin3e380_return lin3e382_date lin3e382_renew lin3e386_cross lin3e386_fund lin3e386_offer lin3e407_stack lin3e408_start lin3e41_fin lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e255_run lin3e203_ret lin3e25_body lin3r_rules lin3e372_entry lin3e368_opening lin3e374_dates lin3e236_fresh lin3e257_budget lin3e241_size lin3e256_join lin3e243_affine lin3e243_range lin3e378_visit lin3e378_bounds lin3e245_window lin3e245_fire lin3e237_amount lin3e380_return.
Import ListNotations.
From L3 Require Import lin3e382_renew lin3e252_class lin3e253_transfer lin3e41_fin lin3e382_date lin3e386_fund lin3e386_cross lin3e386_offer lin3e408_start lin3e407_stack lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterShort_tag n tail lim chunks idx wait :=
 let ka:=level n in let irr:=branch n in let r:=seedBalance n in
 exists l R ts w xs b v h f dst,
 let st:=freshL xs (N.to_nat b) in
 recovered n v h f tail R /\ tagged lim (returnReserve n) f /\
 allows4 ka v /\ syncedAt ka xs (N.to_nat b) (update4 ka v) /\
 length ts=30 /\ length xs=6 /\ series3 ka r 19 /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 budget3 ka (last ts 0%Z)=shift3 ka 14 r /\
 c0 -[tm]->+ dst /\
 paired n irr (chunks/2) idx wait l R ts w (shift3 ka 13 r) st dst /\
 DatedBoth n irr l R (specs ka 3) 8 placedMode 48 (brief st) dst.
Lemma cap_date48 n irr r l R ts w xs b dst :
 let ka:=level n in let st:=freshL xs b in
 length ts=30 -> length xs=6 ->
 paired n irr (pairsB irr 8 48) (indexB irr 8 48) (waitB irr 8 48) l R ts w (shift3 ka 13 r) st dst ->
 DatedBoth n irr l R (specs ka 3) 8 placedMode 48 (brief st) dst.
Proof.
 intros ka st Len Size (_ & _ & _ & _ & _ & Tower).
 refine (enter_both n irr l R (ka+5) (ka+6) 3 [d3K ka 0 0 0] [freshL ts w;st]
   8 placedMode 48 _ dst (specs_ok ka 3 ltac:(unfold ka,level;lia)) _ Tower).
 exact (conj (conj I (conj eq_refl Len))
    (conj (conj I (conj eq_refl Size)) (conj eq_refl eq_refl))).
Qed.
Local Opaque path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt shift3.
Theorem short_return_tag n tail lim :
 let ka:=level n in let irr:=branch n in
 1<=n -> branch n=false -> Fin tail -> initialTests n -> lifts3 ka 3 ->
 shortEntry_tag n tail lim (returnReserve n) ->
 afterShort_tag n tail lim (2*pairsB irr 8 48) (indexB irr 8 48) (waitB irr 8 48).
Proof.
 intros ka irr N Br FinR Test G
    (l & R & xs & a & rs & y & v & h & f & c & Rear & Pay & Len & M & F &
     Sync & Ok & Price & Gap & Bad & Run & Pair & Edge).
 set (r:=seedBalance n) in *. set (k:=pairsB irr 8 32) in *.
 set (i:=indexB irr 8 32) in *. set (t:=waitB irr 8 32) in *.
 fold ka irr k i t in Pair,Edge.
 pose proof Pair as (_ & _ & _ & _ & Al & _).
 destruct (guard32 n N Test) as (Count & W & _). fold irr k in Count.
 assert (X:xs<>[]) by (intro E;rewrite E in Len;discriminate).
 assert (Paid:(power (returnSize n)<=Z.of_nat f)%Z)
    by (unfold tagged,returnReserve in Pay;pose proof (power_nonnegative (returnSize n));lia).
 pose proof (offer_short n r 19 9 xs a v h R f tail Br FinR Gap Ok Rear Paid X F ltac:(lia) Al Sync) as Offer.
 destruct (carry_refusal n irr k i t l _ rs y r 19 9 xs a c
    (fun ys b Rt=>recovered n v h f tail Rt /\ syncedAt ka ys (N.to_nat b) (update4 ka v))
    (proj2 Test) G (window_shrink _ _ _ _ 17 W ltac:(lia) ltac:(lia))
    ltac:(lia) Count F ltac:(lia) Price Pair Edge Offer)
   as (us & b & ts & w & Rt & dst & (Size & Keep & Syn) & V & P & Renew & L & Step & Next).
 rewrite M in L. rewrite Len in Size.
 replace (k+64) with (pairsB irr 8 48) in Next by (unfold k;destruct irr;reflexivity).
 replace (i+128) with (indexB irr 8 48) in Next by (unfold i;destruct irr;reflexivity).
 replace (t+32) with (waitB irr 8 48) in Next by (unfold t;destruct irr;reflexivity).
 exists l,Rt,ts,w,us,b. exists v,h,f,dst.
 split;[exact Keep|]. split;[exact Pay|]. split;[exact Ok|]. split;[exact Syn|].
 split;[exact L|]. split;[exact Size|]. split;[exact F|]. split;[exact V|].
 split;[exact P|]. split;[exact Renew|]. split;[exact (progress_trans _ _ _ _ Run Step)|].
 rewrite Nat.mul_comm,Nat.div_mul by lia.
 exact (conj Next (cap_date48 n irr r l Rt ts w us _ dst L Size Next)).
Qed.
Local Opaque returnReserve shortEntry_tag afterShort_tag.
