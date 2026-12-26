From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e255_clock lin3e221_loop lin3e255_run lin3e38_up lin3e236_turns lin3e229_window lin3e137_cnt lin3e228_two lin3e372_split lin3e236_fresh lin3e256_join lin3e256_boundary lin3e244_cap lin3e244_move lin3e243_affine lin3e243_range.
Import ListNotations.
From L3 Require Import lin3e372_fresh lin3e378_visit lin3e378_series.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem until_full q n irr k i t l R rs y r h u st c :
 let ka:=level n in let ds:=specs ka 3 in let run:=4*q+3 in
 lifts ka 3 -> window ka i t (4*q+5) -> length rs+2*q<=32 ->
 2*(k+4*run)<=cntA (S n) irr ->
 series3 ka r h -> u+length (rsOf st)+2*q<=h -> digit st+q=3 ->
 paired n irr k i t l R rs y (shift3 ka u r) st c ->
 exists xs v z,
 let a:=i+32*q in let b:=t+8*q in let top:=triple ka a b xs v in
 length xs=length rs+2*q /\ digit z=3 /\
 fullRow ka a b xs v 3 /\
 path run ds ka i t [freshL rs y;st]=Some [top;z].
Proof.
 revert k i t rs y u st c.
 induction q as [|q IH];intros k i t rs y u st c ka ds run L W B J F M E H.
 - destruct H as (_ & _ & _ & _ & _ & _ & Al & _).
   destruct (first_three ka i t rs y 2 3 0 0 0 ltac:(unfold ka,level;lia)
     L W (le_n _) ltac:(lia) Al) as (_ & Len & Both & Pass & Ready).
   exists rs,y,st. rewrite !Nat.mul_0_r,!Nat.add_0_r.
   split;[reflexivity|]. split;[lia|]. split.
   + unfold fullRow. replace (i+24) with (thrice nextEight i) by (unfold thrice,twice,nextEight;lia).
     replace (t+6) with (thrice twoExtra t) by (unfold thrice,twice,twoExtra;lia).
     exact (conj Len (conj Both (conj Pass Ready))).
   + exact (lower_three ka i t 3 rs y st Ready).
 - unfold run in J. pose proof H as (_ & _ & _ & _ & Al & _).
   destruct (upper_slot ka (shift3 ka u r) st ltac:(lia)
      (series_cap ka r h u (rsOf st) F ltac:(lia))) as (Free & Tick & Digit & Size).
   pose proof (proj1 (next_zone ka r h u st ltac:(unfold ka,level;lia) F
      ltac:(lia) ltac:(lia) Al Free)) as Next.
   destruct (visit n irr k i t l R rs y (shift3 ka u r) st c _ L
      (window_shrink _ _ _ _ 5 W ltac:(lia) ltac:(lia)) ltac:(lia) ltac:(lia)
      (F u ltac:(lia)) Tick Next H) as (xs & v & dst & Len & X & _ & Y).
   assert (W1:window ka (i+32) (t+8) (4*q+5)).
   { apply (window_tail ka i t (4*q+5) 4);[replace (4+(4*q+5)) with (4*S q+5) by lia;exact W|lia]. }
   destruct (IH (k+16) (i+32) (t+8) xs v (S u) (advance3 ka (shift3 ka u r) st) dst L W1 ltac:(lia) ltac:(lia)
     F ltac:(lia) ltac:(lia) Y) as (ys & w & z & Len1 & D & Full & Z0).
   exists ys,w,z. split;[lia|]. split;[exact D|].
   replace (i+32*S q) with (i+32+32*q) by lia.
   replace (t+8*S q) with (t+8+8*q) by lia. split;[exact Full|].
   replace run with (4+(4*q+3)) by (unfold run;lia).
   apply path_split. eexists. exact (conj X Z0).
Qed.
