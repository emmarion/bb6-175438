From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_sweepv lin3e107_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e130_cy lin3e111_item lin3e123_tg lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma vend_cancel s g hd p f :
 vend s true g = Some (KV,hd,p,f) -> (Z.of_N g+f) mod 4=0.
Proof.
 destruct s as [[[k a] q] i]. unfold vend. cbv zeta.
 destruct k; [idtac | destruct a as [|x [|y xs]] | destruct (bres i) as [|[|[|[|r]]]] eqn:Hb];
 repeat match goal with
 | |- context [if ?t then _ else _] => destruct t
 end; intro H; try discriminate; match type of H with Some (_,_,_,?e) = _ => assert (f=e) by congruence end; lia.
Qed.
Definition span_to_Dd xs gs := Z.of_nat (ilen xs + tlenN gs + 15).
Theorem sweep_cancel s xs gs g hd p f :
 vsweepY s (xs++[XO (OA gs g)])=Some (KV,hd,p,f) ->
 (Z.of_nat (ilen (xs++[XO (OA gs g)]))+f) mod 4=span_to_Dd xs gs mod 4.
Proof.
 rewrite vsweepY_app. destruct (vsweepY s xs) as [u|];[|discriminate].
 cbn [vsweepY vitemX vobjX vobj]. destruct (vtrain u gs) as [v|];[|discriminate].
 destruct (vend v true g) as [w|] eqn:H;[|discriminate].
 intro E. injection E as E. subst w. pose proof (vend_cancel _ _ _ _ _ H).
 unfold span_to_Dd. rewrite ilen_app. cbn [ilen ilen1 olen1]. lia.
Qed.
