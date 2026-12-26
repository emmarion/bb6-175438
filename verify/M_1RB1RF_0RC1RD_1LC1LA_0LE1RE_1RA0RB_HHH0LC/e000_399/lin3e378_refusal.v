From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e229_window lin3e236_fresh lin3e236_turns lin3e243_affine lin3e243_range lin3e255_clock lin3e255_depth lin3e255_run lin3e255_tick lin3e256_join lin3e369_depth lin3e372_split lin3e378_calls lin3e378_series lin3e378_visit lin3e38_up lin3e41_fin lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e228_loop lin3e255_clock lin3e255_tick lin3e221_loop lin3e255_run lin3e255_depth lin3e38_up lin3e236_turns lin3e229_window lin3e137_cnt lin3e369_depth lin3r_rules lin3e372_split lin3e236_fresh lin3e256_join lin3e243_affine lin3e243_range.
Import ListNotations.
From L3 Require Import lin3e378_visit lin3e378_series lin3e378_calls.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition boundary n irr k i t l R run start c :=
 let ka:=level n in let ds:=specs ka 3 in
 exists xs v z dst,
 let a:=i+8*(run-3) in let b:=t+2*(run-3) in let top:=triple ka a b xs v in
 digit z=3 /\ fullRow ka a b xs v 3 /\
 (forall p,p<=run -> exists mid, path p ds ka i t start=Some mid) /\
 path run ds ka i t start=Some [top;z] /\
 path (S run) ds ka i t start=None /\
 c -[tm]->+ dst /\
 TowerBoth n irr (k+4*run) (i+8*run) (t+2*run) l R ds [top;z] dst.
Local Opaque path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt.
Theorem depth_refusal d q n irr k i t l R rs y r h u st c :
 let ka:=level n in let ds:=specs ka 3 in let run:=4*q+3 in
 3<=d -> run<turns d ->
 lifts ka 3 -> window ka i t (4*q+5) -> length rs+2*q<=32 ->
 2*(k+4*run)<=cntA (S n) irr ->
 series3 ka r h -> u+length (rsOf st)+2*q<=h -> digit st+q=3 ->
 paired n irr k i t l R rs y (shift3 ka u r) st c ->
 path (turns d) ds ka i t [freshL rs y;st]=None /\
 boundary n irr k i t l R run [freshL rs y;st] c.
Proof.
 intros ka ds run D U L W B J F M E H.
 destruct (until_full q n irr k i t l R rs y r h u st c L W B J F M E H)
    as (xs & v & z & Len & Digit & Full & Path).
 set (top:=triple ka (i+32*q) (t+8*q) xs v) in *.
 assert (Ref:refused ds ka (i+8*run) (t+2*run) [top;z])
   by exact (refused_pair _ _ _ _ _ _ _ (proj1 (proj2 Full)) Digit).
 pose proof H as (_ & _ & _ & _ & _ & Two).
 assert (W1:window ka i t (run-1+3)) by
   (replace (run-1+3) with (4*q+5) by (unfold run;lia);exact W).
 destruct (first_refusal d run n irr k i t l R (ka+5) (ka+6) 3 [d3K ka 0 0 0]
    _ _ c 3 D ltac:(unfold run in *;lia) (specs_ok ka 3 ltac:(unfold ka,level;lia))
    ltac:(lia) W1 J Path Ref Two) as (Before & Fail & _ & dst & P & End).
 split;[exact Fail|]. exists xs,v,z,dst.
 replace (i+8*(run-3)) with (i+32*q) by (unfold run;lia).
 replace (t+2*(run-3)) with (t+8*q) by (unfold run;lia).
 split;[exact Digit|]. split;[exact Full|]. split;[exact Before|]. split;[exact Path|].
 split;[|exact (conj P End)].
 fold ka ds. destruct (path (S run) ds ka i t [freshL rs y;st]) as [out|] eqn:X;[|reflexivity].
 replace (S run) with (run+1) in X by lia. apply path_split in X.
 destruct X as (mid & Y & Z0). fold ka ds run top in Path. rewrite Path in Y. injection Y as <-.
 apply path_one in Z0. unfold tick in Z0. unfold refused in Ref.
 rewrite Ref in Z0. discriminate.
Qed.
