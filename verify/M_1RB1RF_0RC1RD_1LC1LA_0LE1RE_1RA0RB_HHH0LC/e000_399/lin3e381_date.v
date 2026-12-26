From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_clock lin3e221_loop lin3e255_run lin3e38_up lin3e236_turns lin3e137_cnt lin3e368_origin lin3e228_two lin3r_rules lin3e372_entry lin3e368_opening lin3e374_dates lin3e236_fresh lin3e257_budget lin3e377_date lin3e256_join lin3e243_affine lin3e243_range lin3e378_visit lin3e246_stop lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e381_forms lin3e381_reset lin3e381_resume lin3e381_guards lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition entry16 n r v (P:nat -> side -> Prop) :=
 let ka:=level n in let irr:=branch n in
 exists y tail R l rs w dst,
 let st:=rowAgain ka r v y in
 P y tail /\ tailRows irr tail=den R 0inf /\
 series3 ka r 14 /\ length rs=14 /\ length (rsOf st)=2 /\ digit st=0 /\
 c0 -[tm]->+ dst /\
 paired n irr (pairsB irr 8 16) (indexB irr 8 16) (waitB irr 8 16) l R rs w (shift3 ka 5 r) st dst /\
 DatedBoth n irr l R (specs ka 3) 8 twoMode 16 (brief st) dst.
Lemma redated n irr r v y l R rs w dst :
 let ka:=level n in let st:=rowAgain ka r v y in
 length rs=14 -> length (rsOf st)=2 ->
 paired n irr (pairsB irr 8 16) (indexB irr 8 16) (waitB irr 8 16) l R rs w (shift3 ka 5 r) st dst ->
 DatedBoth n irr l R (specs ka 3) 8 twoMode 16 (brief st) dst.
Proof.
 intros ka st Len Size (_ & _ & _ & _ & _ & Tower).
 refine (enter_both n irr l R (ka+5) (ka+6) 3 [d3K ka 0 0 0] [freshL rs w;st]
   8 twoMode 16 _ dst (specs_ok ka 3 ltac:(unfold ka,level;lia)) _ Tower).
 exact (conj (conj I (conj eq_refl Len))
    (conj (conj I (conj eq_refl Size)) (conj eq_refl eq_refl))).
Qed.
Theorem date_return n r v l P src :
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 0 in let i:=indexB irr 8 0 in let t:=waitB irr 8 0 in
 let left:=restAt ka irr (cntA (S n) irr) (k+60) l in
 1<=n -> initialTests n -> series3 ka r 14 -> (p4 (shape n)<=Z.of_nat v)%Z ->
 c0 -[tm]->+ src ->
 FourthState ka 0 0 (i+96) (t+24) 12 left r v 3 (paidRows n P src) ->
 entry16 n r v P.
Proof.
 intros ka irr k i t left N Test F Price H State.
 destruct (return_guards n N Test) as (_ & Count & _ & W & I0).
 fold ka irr k in Count,W,I0.
 assert (J:2*fourMore (k+60)<=cntA (S n) irr) by (unfold fourMore;lia).
 assert (Id:relayIndex irr (k+60) (thrice nextEight (i+96))) by
   (unfold i,k;destruct irr;reflexivity).
 assert (U:window ka (thrice nextEight (i+96)) (thrice twoExtra (t+24)) 2).
 { replace (thrice nextEight (i+96)) with (i+8*15) by (unfold thrice,twice,nextEight;lia).
   replace (thrice twoExtra (t+24)) with (t+2*15) by (unfold thrice,twice,twoExtra;lia).
   exact (window_tail ka i t 2 15 (window_shrink _ _ _ _ 17 W ltac:(lia) ltac:(lia)) (le_n _)). }
 destruct (resume_rows n irr (k+60) (i+96) (t+24) 12 l r v P src I0 Id J U
   (fun j A=>F j ltac:(lia)) Price State)
   as (y & tail & R & rs & w & dst & Pay & Rear & Len & Size & D & Step & Pair).
 assert (K1:fourMore (k+60)=pairsB irr 8 16) by (unfold k;destruct irr;reflexivity).
 assert (I1:fourth nextEight (i+96)=indexB irr 8 16) by (unfold i;destruct irr;reflexivity).
 assert (T1:fourth twoExtra (t+24)=waitB irr 8 16) by (unfold t;destruct irr;reflexivity).
 rewrite K1,I1,T1 in Pair.
 exists y,tail,R,l. exists rs,w,dst.
 split;[exact Pay|]. split;[exact Rear|]. split;[exact F|]. split;[exact Len|].
 split;[exact Size|]. split;[exact D|]. split;[exact (progress_trans _ _ _ _ H Step)|].
 exact (conj Pair (redated _ _ _ _ _ _ _ _ _ _ Len Size Pair)).
Qed.
