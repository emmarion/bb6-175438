From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e216_room lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e228_two lin3e229_window lin3e236_fresh lin3e236_push lin3e236_turns lin3e237_amount lin3e241_size lin3e243_affine lin3e243_range lin3e245_fire lin3e245_window lin3e250_gaps lin3e251_action lin3e251_deposit lin3e251_loaded lin3e251_loop lin3e251_offer lin3e255_run lin3e368_origin lin3e36_res lin3e378_refusal lin3e378_visit lin3e379_expose lin3e382_action lin3e382_edge lin3e382_fund lin3e38_up lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e223_cycle lin3e221_loop lin3e255_run lin3e38_up lin3e236_turns lin3e229_window lin3e137_cnt lin3e368_origin lin3e228_two lin3e216_room lin3e36_res lin3r_rules lin3e236_fresh lin3e241_size lin3e243_affine lin3e243_range lin3e378_visit lin3e245_window lin3e245_fire lin3e237_amount lin3e378_refusal lin3e250_gaps lin3e251_loaded lin3e251_action lin3e251_deposit lin3e251_loop lin3e251_offer lin3e379_expose lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e382_fund lin3e382_action lin3e382_edge lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition placedRows n irr k i t l R r u xs a e m src :=
 let ka:=level n in let z:=fill3 ka r u xs a in let d:=shift3 ka (3+u) r in
 exists h b ts w dst,
 let st:=reset3 ka d (rsOf z) b in
 (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z b h /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 budget3 ka (last ts 0%Z)=shift3 ka (5+u) r /\
 length ts=m+8 /\ length (rsOf st)=length xs+2 /\
 src -[tm]->+ dst /\
 paired n irr (k+64) (i+128) (t+32) l (stored4 ka h R) ts w (shift3 ka (4+u) r) st dst.
Local Opaque path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned balanceAt shift3.
Theorem place_refusal n irr k i t l R rs y r h u xs a e c :
 let ka:=level n in let st:=freshL xs a in
 lifts ka 3 -> lifts3 ka 3 -> window ka i t 17 -> length rs+6<=32 ->
 2*(k+64)<=cntA (S n) irr -> series3 ka r h ->
 6+length xs+u<=h -> front4 ka+5<=e -> odd4 n<=e -> (p4 e<=Z.of_nat a)%Z ->
 paired n irr k i t l R rs y (shift3 ka u r) st c ->
 boundary n irr k i t l R 15 [freshL rs y;st] c ->
 placedRows n irr k i t l R r u xs a e (length rs) c.
Proof.
 intros ka st L G W Len Count F Room Gap Scale Pay Pair Edge.
 pose proof Pair as (_ & _ & _ & _ & Al & _ & _ & I0 & _ & Id & _).
 assert (Y:(p4 (odd4 n)<=Z.of_nat a)%Z) by exact (Z.le_trans _ _ _ (compare_p4 _ _ Scale) Pay).
 destruct (loaded_price n xs r h u a Room F G Y Al) as (Size & T & Fund & Fit).
 set (z:=visits ka r u 3 st) in *. set (d:=shift3 ka (3+u) r) in *.
 destruct (rise_refusal n irr k i t l R rs y r h u st a c L W Len ltac:(lia) F
   ltac:(change (u+length xs+6<=h);lia) eq_refl T Fund Fit Pair Edge)
    as (A & mid & src & ys & v & P & Q & _ & Rise).
 fold ka in I0. change (length (rsOf z)=S (S (length xs))) in Size.
 assert (I1:i0K ka+4<=firstIndex irr (k+60)) by (unfold firstIndex in *;lia).
 assert (I2:relayIndex irr (k+60) (thrice nextEight (i+96))) by
   (unfold relayIndex,firstIndex,thrice,twice,nextEight in *;lia).
 assert (U:window ka (thrice nextEight (i+96)) (thrice twoExtra (t+24)) 2).
 { replace (thrice nextEight (i+96)) with (i+8*15) by (unfold thrice,twice,nextEight;lia).
   replace (thrice twoExtra (t+24)) with (t+2*15) by (unfold thrice,twice,twoExtra;lia).
   exact (window_tail ka i t 2 15 W (le_n _)). }
 pose proof (offer_place ka d z a R e ltac:(unfold ka,level;lia) Gap Pay) as Offer.
 destruct (action_both n irr (k+60) (i+96) (t+24) (length rs+6) l R r h (3+u) z a 3 3 src _
   I1 I2 ltac:(unfold fourMore;lia) U ltac:(lia) ltac:(lia) F A T Offer Rise)
    as (R' & b & ts & w & dst & (f & Bound & Issued & ->) & V & Price & Renew & M & Run & Next).
 replace (fourMore (k+60)) with (k+64) in Next by (unfold fourMore;lia).
 replace (fourth nextEight (i+96)) with (i+128) in Next by (unfold fourth,thrice,twice,nextEight;lia).
 replace (fourth twoExtra (t+24)) with (t+32) in Next by (unfold fourth,thrice,twice,twoExtra;lia).
 exists f,b,ts,w,dst.
 split;[exact Bound|]. split;[exact Issued|]. split;[exact V|]. split;[exact Price|].
 split;[exact Renew|]. split;[lia|]. split.
 - rewrite reset_fresh3. change (length (rebuilt3 ka d z)=length xs+2).
   rewrite rebuilt3_len. lia.
 - exact (conj (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Run)) Next).
Qed.
