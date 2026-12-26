From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e236_fresh lin3e237_amount lin3e241_size lin3e243_affine lin3e243_range lin3e244_cap lin3e244_five lin3e245_fire lin3e245_window lin3e250_gaps lin3e251_action lin3e251_deposit lin3e251_loaded lin3e251_loop lin3e251_offer lin3e256_join lin3e257_budget lin3e263_age lin3e283_age lin3e368_opening lin3e372_entry lin3e374_dates lin3e378_visit lin3e381_forms lin3e381_next lin3e381_reset lin3e382_fund lin3e382_place lin3e38_up lin3e41_fin lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e221_loop lin3e38_up lin3r_rules lin3e372_entry lin3e368_opening lin3e374_dates lin3e236_fresh lin3e257_budget lin3e263_age lin3e283_age lin3e241_size lin3e256_join lin3e244_cap lin3e243_affine lin3e243_range lin3e378_visit lin3e245_window lin3e245_fire lin3e244_five lin3e237_amount lin3e250_gaps lin3e381_reset lin3e381_forms lin3e381_next lin3e251_loaded lin3e251_action lin3e251_deposit lin3e251_loop lin3e251_offer.
Import ListNotations.
From L3 Require Import lin3e382_fund lin3e382_place lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition placedMode := Stamp (established 8 1 1) 0 0.
Definition at32 n r (P:nat -> side -> Prop) e chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 exists y tail R l xs h b ts w dst,
 let z:=fill3 ka r 5 xs y in let d:=shift3 ka 8 r in
 let st:=reset3 ka d (rsOf z) b in
 P y tail /\ tailRows irr tail=den R 0inf /\ series3 ka r 14 /\
 aligned3 ka (shift3 ka 5 r) (freshL xs y) /\
 length xs=2 /\ length ts=22 /\ length (rsOf st)=4 /\
 (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z b h /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 budget3 ka (last ts 0%Z)=shift3 ka 10 r /\
 c0 -[tm]->+ dst /\
 paired n irr (chunks/2) idx wait l (stored4 ka h R) ts w (shift3 ka 9 r) st dst /\
 DatedBoth n irr l (stored4 ka h R) (specs ka 3) 8 placedMode 32 (brief st) dst.
Lemma date32 n irr r l R ts w z b dst :
 let ka:=level n in let st:=reset3 ka (shift3 ka 8 r) (rsOf z) b in
 length ts=22 -> length (rsOf st)=4 ->
 paired n irr (pairsB irr 8 32) (indexB irr 8 32) (waitB irr 8 32) l R ts w (shift3 ka 9 r) st dst ->
 DatedBoth n irr l R (specs ka 3) 8 placedMode 32 (brief st) dst.
Proof.
 intros ka st Len Size (_ & _ & _ & _ & _ & Tower).
 refine (enter_both n irr l R (ka+5) (ka+6) 3 [d3K ka 0 0 0] [freshL ts w;st]
   8 placedMode 32 _ dst (specs_ok ka 3 ltac:(unfold ka,level;lia)) _ Tower).
 exact (conj (conj I (conj eq_refl Len))
    (conj (conj I (conj eq_refl Size)) (conj eq_refl eq_refl))).
Qed.
Local Opaque lin3e255_run.path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt shift3.
Theorem next_placement n r v (P:nat -> side -> Prop) e chunks idx wait :
 let ka:=level n in let irr:=branch n in
 1<=n -> initialTests n -> lifts3 ka 3 -> front4 ka+5<=e -> odd4 n<=e ->
 (forall y tail, P y tail -> (p4 e<=Z.of_nat y)%Z) ->
 edge31 n r v P chunks idx wait ->
 at32 n r P e (2*pairsB irr 8 32) (indexB irr 8 32) (waitB irr 8 32).
Proof.
 intros ka irr N Test G Gap Scale Money (y & tail & R & l & rs & w & c & Pay & Rear & F &
   Len & Size & D & H & Pair & Clock & Edge & _).
 fold ka irr in Size,Pair,Edge.
 unfold rowAgain in Size,Pair,Edge.
 rewrite reset_fresh3,Nat2N.id in Size,Pair,Edge.
 set (xs:=rebuilt3 ka (shift3 ka 4 r) (both3 ka r v)) in *.
 change (length xs=2) in Size.
 set (k:=pairsB irr 8 16) in *. set (i:=indexB irr 8 16) in *. set (t:=waitB irr 8 16) in *.
 destruct (place_refusal n irr k i t l R rs w r 14 5 xs y e c (proj2 Test) G
   (proj2 (guards16 n N Test)) ltac:(rewrite Len;lia) (room32 n N) F ltac:(rewrite Size;lia)
   Gap Scale (Money _ _ Pay) Pair Edge)
   as (h & b & ts & w' & dst & Bound & Issued & V & Price & Renew & M & S0a & Step & Next).
 rewrite Len in M. rewrite Size in S0a.
 replace (k+64) with (pairsB irr 8 32) in Next by (unfold k;destruct irr;reflexivity).
 replace (i+128) with (indexB irr 8 32) in Next by (unfold i;destruct irr;reflexivity).
 replace (t+32) with (waitB irr 8 32) in Next by (unfold t;destruct irr;reflexivity).
 exists y,tail,R,l,xs. exists h,b,ts,w',dst.
 split;[exact Pay|]. split;[exact Rear|]. split;[exact F|]. split;[exact (proj1 (proj2 (proj2 (proj2 (proj2 Pair)))))|]. split;[exact Size|].
 split;[exact M|]. split;[exact S0a|]. split;[exact Bound|]. split;[exact Issued|].
 split;[exact V|]. split;[exact Price|]. split;[exact Renew|]. split;[exact (progress_trans _ _ _ _ H Step)|].
 rewrite Nat.mul_comm,Nat.div_mul by lia.
 exact (conj Next (date32 n irr r l _ ts w' (fill3 ka r 5 xs y) b dst M S0a Next)).
Qed.
