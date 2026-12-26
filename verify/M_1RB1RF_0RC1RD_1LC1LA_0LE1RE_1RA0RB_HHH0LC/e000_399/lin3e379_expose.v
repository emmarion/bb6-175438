From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e255_clock lin3e221_loop lin3e255_run lin3e38_up lin3e229_window lin3e137_cnt lin3r_rules lin3e236_fresh lin3e256_join lin3e244_cap lin3e244_move lin3e243_affine lin3e243_range lin3e378_visit lin3e378_series.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint visits ka r u q st :=
 match q with
 | 0=>st
 | S p=>visits ka r (S u) p (advance3 ka (shift3 ka u r) st)
 end.
Theorem before_full q n irr k i t l R rs y r h u st c :
 let ka:=level n in let ds:=specs ka 3 in let run:=4*q+3 in
 lifts ka 3 -> window ka i t (4*q+5) -> length rs+2*q<=32 ->
 2*(k+4*run)<=cntA (S n) irr ->
 series3 ka r h -> u+length (rsOf st)+2*q<=h -> digit st+q=3 ->
 paired n irr k i t l R rs y (shift3 ka u r) st c ->
 exists xs v dst,
 length xs=length rs+2*q /\
 path (4*q) ds ka i t [freshL rs y;st]=Some [freshL xs v;visits ka r u q st] /\
 c -[tm]->* dst /\
 paired n irr (k+16*q) (i+32*q) (t+8*q) l R xs v (shift3 ka (q+u) r)
    (visits ka r u q st) dst.
Proof.
 revert k i t rs y u st c.
 induction q as [|q IH];intros k i t rs y u st c ka ds run L W B J F M E H.
 - exists rs,y,c. rewrite !Nat.mul_0_r,!Nat.add_0_r.
   split;[reflexivity|]. split;[reflexivity|]. split;[apply evstep_refl|exact H].
 - unfold run in J. pose proof H as (_ & _ & _ & _ & Al & _).
   destruct (upper_slot ka (shift3 ka u r) st ltac:(lia)
      (series_cap ka r h u (rsOf st) F ltac:(lia))) as (Free & Tick & Digit & Size).
   pose proof (proj1 (next_zone ka r h u st ltac:(unfold ka,level;lia) F
      ltac:(lia) ltac:(lia) Al Free)) as Next.
   destruct (visit n irr k i t l R rs y (shift3 ka u r) st c _ L
      (window_shrink _ _ _ _ 5 W ltac:(lia) ltac:(lia)) ltac:(lia) ltac:(lia)
      (F u ltac:(lia)) Tick Next H) as (xs & v & dst & Len & X & P & Y).
   assert (W1:window ka (i+32) (t+8) (4*q+5)).
   { apply (window_tail ka i t (4*q+5) 4);[replace (4+(4*q+5)) with (4*S q+5) by lia;exact W|lia]. }
   destruct (IH (k+16) (i+32) (t+8) xs v (S u) (advance3 ka (shift3 ka u r) st) dst L W1 ltac:(lia) ltac:(lia)
     F ltac:(lia) ltac:(lia) Y) as (ys & w & endc & Len1 & Z0 & Run & End).
   exists ys,w,endc. split;[lia|]. split.
   + replace (4*S q) with (4+4*q) by lia. apply path_split. eexists. exact (conj X Z0).
   + split;[exact (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ P Run))|].
     replace (i+32*S q) with (i+32+32*q) by lia.
     replace (t+8*S q) with (t+8+8*q) by lia.
     replace (k+16*S q) with (k+16+16*q) by lia.
     replace (S q+u) with (q+S u) by lia. exact End.
Qed.
