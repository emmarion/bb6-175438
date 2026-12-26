From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e137_cnt lin3e203_ret lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e228_two lin3e229_window lin3e236_fresh lin3e236_push lin3e236_turns lin3e237_amount lin3e241_size lin3e243_affine lin3e243_range lin3e244_cap lin3e245_fire lin3e245_window lin3e251_action lin3e251_loaded lin3e251_loop lin3e251_resume lin3e252_class lin3e253_transfer lin3e255_run lin3e25_body lin3e368_opening lin3e368_origin lin3e36_res lin3e378_refusal lin3e378_visit lin3e380_budget lin3e382_action lin3e382_edge lin3e382_fund lin3e385_gap lin3e386_cross lin3e386_fund lin3e38_up lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e223_cycle lin3e221_loop lin3e255_run lin3e38_up lin3e236_turns lin3e229_window lin3e137_cnt lin3e368_origin lin3e228_two lin3e203_ret lin3e25_body lin3e36_res lin3r_rules lin3e368_opening lin3e236_fresh lin3e241_size lin3e244_cap lin3e243_affine lin3e243_range lin3e378_visit lin3e245_window lin3e245_fire lin3e237_amount lin3e378_refusal lin3e380_budget lin3e251_loaded lin3e251_action lin3e251_resume lin3e251_loop lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e382_fund lin3e382_edge lin3e252_class lin3e253_transfer lin3e385_gap lin3e386_fund lin3e386_cross lin3e382_action lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem offer_short n r H u xs a v h R f tail :
 let ka:=level n in let z:=fill3 ka r u xs a in let d:=shift3 ka (3+u) r in
 let ys:=rebuilt3 ka d z in
 branch n=false -> Fin tail -> paidGap n h -> allows4 ka v ->
 mk6 *> end_train (exitHeight n) f tail=den R 0inf ->
 (power (returnSize n)<=Z.of_nat f)%Z ->
 xs<>[] -> series3 ka r H -> 5+length xs+u<=H ->
 aligned3 ka (shift3 ka u r) (freshL xs a) -> syncedAt ka xs a v ->
 offers4 ka d z a (stored4 ka h R)
   (fun b next=>recovered n v h f tail next /\ syncedAt ka ys (N.to_nat b) (update4 ka v)).
Proof.
 intros ka z d ys Br F Gap Ok Rear Far X Series Size Al (Sync & <-)
   g gf rho m s inc St M Y.
 destruct (transfer4 ka r H u xs a g gf rho m s inc ltac:(unfold ka,level;lia) X Series Size Al St M Y)
    as (E & _ & Next).
 destruct (pass_train n _ h R f tail s (inc+m)%N _ Br F Gap Ok Rear Far (proj1 (proj1 M)) E)
   as (Rt & Keep & Step).
 exists Rt. exact (conj (conj Keep (Next Sync)) Step).
Qed.
Definition shiftedPair n irr k i t l r u m (post:list Z->N->list run->Prop) c :=
 let ka:=level n in
 exists xs b ts w R dst,
 post xs b R /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 budget3 ka (last ts 0%Z)=shift3 ka (5+u) r /\
 length ts=m+8 /\ c -[tm]->+ dst /\
 paired n irr (k+64) (i+128) (t+32) l R ts w (shift3 ka (4+u) r)
   (freshL xs (N.to_nat b)) dst.
Local Opaque path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned balanceAt shift3.
Theorem carry_refusal n irr k i t l R rs y r h u xs a c (post:list Z->N->list run->Prop) :
 let ka:=level n in let st:=freshL xs a in let z:=fill3 ka r u xs a in
 let d:=shift3 ka (3+u) r in
 lifts ka 3 -> lifts3 ka 3 -> window ka i t 17 -> length rs+6<=32 ->
 2*(k+64)<=cntA (S n) irr -> series3 ka r h ->
 6+length xs+u<=h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 paired n irr k i t l R rs y (shift3 ka u r) st c ->
 boundary n irr k i t l R 15 [freshL rs y;st] c ->
 offers4 ka d z a R (post (rebuilt3 ka d z)) ->
 shiftedPair n irr k i t l r u (length rs)
   (fun ys b Rt=>length ys=length xs+2 /\ post ys b Rt) c.
Proof.
 intros ka st z d L G W Len Count F Room Y Pair Edge Offer.
 pose proof Pair as (_ & _ & _ & _ & Al & _ & _ & I0 & _ & Id & _).
 destruct (loaded_price n xs r h u a Room F G Y Al) as (Size & T & Fund & Fit).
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
 destruct (action_both n irr (k+60) (i+96) (t+24) (length rs+6) l R r h (3+u) z a 3 3 src _
   I1 I2 ltac:(unfold fourMore;lia) U ltac:(lia) ltac:(lia) F A T Offer Rise)
    as (R' & b & ts & w & dst & After & V & Price & Renew & M & Run & Next).
 replace (fourMore (k+60)) with (k+64) in Next by (unfold fourMore;lia).
 replace (fourth nextEight (i+96)) with (i+128) in Next by (unfold fourth,thrice,twice,nextEight;lia).
 replace (fourth twoExtra (t+24)) with (t+32) in Next by (unfold fourth,thrice,twice,twoExtra;lia).
 rewrite reset_fresh3 in Next.
 exists (rebuilt3 ka d z),b,ts,w,R',dst.
 split;[split;[rewrite rebuilt3_len;lia|exact After]|].
 split;[exact V|]. split;[exact Price|]. split;[exact Renew|]. split;[lia|].
 exact (conj (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Run)) Next).
Qed.
