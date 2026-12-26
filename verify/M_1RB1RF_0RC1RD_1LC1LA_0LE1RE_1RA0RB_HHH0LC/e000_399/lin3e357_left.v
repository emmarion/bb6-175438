From L3 Require lin3r5_chain.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3d26_debris lin3d27_death lin3d31_child lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e196_short lin3c9_glue lin3s_frame lin3d0_closure lin3e106_width lin3e356_saved lin3e354_saved.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stk_len ds : lsLen (lin3k_phi.stk ds)=rl (enc ds).
Proof.
 induction ds as [|a ds IH];[reflexivity|].
 change (lsLen (lin3k_phi.stk ds++[a+2])=rl (lin3k_phi.dt a++enc ds)). rewrite lsLen_app,rl_app,IH.
 cbn [lsLen]. destruct a;[change (rl (lin3k_phi.dt 0)) with 3;lia|]. cbn [lin3k_phi.dt]. rewrite rl_app,rl_rep.
 change (rl [T1]) with 4. lia.
Qed.
Lemma parent_len q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (enc (dg X++[0]))=Some (2::b::K) ->
 lsLen (c7toks (keyE h) b++K++[0;3+n])=B+7.
Proof.
 intros H A T. destruct (saved_cells _ _ _ _ _ _ _ _ H A T) as (U & L & _ & C & E).
 pose proof (saved_width _ _ _ _ _ _ U H L C) as W.
 rewrite app_assoc,E,lsLen_app,stk_len.
 change (rl (enc (1::dg U))) with (4+rl (enc (dg U))).
 change (3+n+(5+rl (enc (dg U)))=B+6) in W. cbn [lsLen]. lia.
Qed.
Definition shed p := lin3d26_debris.dstk (Mdeath p 2).
Lemma shed_four p : (Z.of_nat (lsLen (shed p)) mod 4=0)%Z.
Proof.
 induction p as [|p IH];[reflexivity|].
 unfold shed in *. rewrite Mdeath_cons. cbn [lin3d26_debris.dstk].
 rewrite lsLen_app. cbn [lsLen]. rewrite lin3r5_chain.Lp_S. lia.
Qed.
