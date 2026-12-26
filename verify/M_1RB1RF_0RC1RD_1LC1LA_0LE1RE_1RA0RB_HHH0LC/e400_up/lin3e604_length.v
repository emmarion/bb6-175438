From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith Lia ZArith NArith Streams.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3c3_marker lin3e9_inv lin3e50_btrain lin3e51_sweepv lin3e106_width lin3e107_cons lin3e107_cfold lin3e111_item lin3e130_cy.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma zero_stream (i:nat) : Str_nth i 0inf=S0.
Proof. induction i;[reflexivity|exact IHi]. Qed.
Lemma tail_cutoff (r:side) :
 (exists ys,r=ys *> 0inf) -> exists N,forall k,N<=k -> Str_nth k r=S0.
Proof.
 intros (ys & ->). exists (length ys). intros k B.
 rewrite Str_nth_app by exact B. apply zero_stream.
Qed.
Lemma no_shift (r:side) (xs ys:list Sym) :
 (exists t,r=t *> 0inf) -> Str_nth 0 r=S1 -> xs *> r=ys *> r ->
 length xs<=length ys.
Proof.
 intros H Head E. destruct (tail_cutoff r H) as (N & B).
 destruct (le_dec (length xs) (length ys));[assumption|].
 assert (F:forall m k,N<=m+k -> Str_nth k r=S0).
 { induction m as [|m IH];intros k L;[apply B;lia|].
   pose proof (f_equal (Str_nth (length xs+k)) E) as U.
   rewrite !Str_nth_app in U by lia.
   replace (length xs+k-length xs) with k in U by lia.
   rewrite U. apply IH. lia. }
 specialize (F N 0 ltac:(lia)). congruence.
Qed.
Lemma den_word R : exists t,den R 0inf=t *> 0inf.
Proof.
 induction R as [|[b n] R [t H]];[exists (@nil Sym);reflexivity|].
 exists ([b]^^(N.to_nat n)++t). cbn [den]. rewrite H,Str_app_assoc. reflexivity.
Qed.
Lemma trail_word gs R : exists t,trailR gs (den R 0inf)=t *> 0inf.
Proof.
 induction gs as [|g gs [t H]];[exact (den_word R)|].
 exists ([S1]^^6++[S0]^^(N.to_nat g)++t). cbn [trailR]. rewrite H,!Str_app_assoc. reflexivity.
Qed.
Lemma item_width its r : exists xs,itemsV its r=xs *> r /\ length xs=ilen its.
Proof.
 change Sym with sym in *. induction its as [|[[gs g|p g|gs g]|g] its (xs & E & L)].
 - exists (@nil Sym). split;reflexivity.
 - exists (trainL (List.map N.to_nat gs)++Dd++[S0]^^(N.to_nat g)++xs).
   cbn [itemsV objsV ilen ilen1 olen1]. rewrite trainR_L,E,!Str_app_assoc.
   split;[reflexivity|]. change Sym with sym in *. rewrite !length_app,trainL_len,len_p1,L. change (length Dd) with 15. lia.
 - exists (fzBL p (N.to_nat g)++xs).
   cbn [itemsV objsV ilen ilen1 olen1]. change Sym with sym in *. rewrite fzB_L,E,Str_app_assoc,length_app,L. auto.
 - exists (trainL (List.map N.to_nat gs)++Db++[S0]^^(N.to_nat g)++xs).
   cbn [itemsV objsV ilen ilen1 olen1]. rewrite trainR_L,E,!Str_app_assoc.
   split;[reflexivity|]. change Sym with sym in *. rewrite !length_app,trainL_len,len_p1,L. change (length Db) with 14. lia.
 - exists (mk6++[S0]^^(N.to_nat g)++xs).
   cbn [itemsV ilen ilen1]. rewrite E,!Str_app_assoc. split;[reflexivity|].
   change Sym with sym in *. rewrite !length_app,len_p1,L. change (length mk6) with 6. lia.
Qed.
Theorem same_length its js g gs R :
 let r:=trailR (g::gs) (den R 0inf) in
 itemsV its r=itemsV js r -> ilen its=ilen js.
Proof.
 intros r E. destruct (item_width its r) as (xs & X & L).
 destruct (item_width js r) as (ys & Y & K).
 rewrite X,Y in E. rewrite <-L,<-K. pose proof (trail_word (g::gs) R) as F.
 exact (Nat.le_antisymm _ _ (no_shift r xs ys F eq_refl E) (no_shift r ys xs F eq_refl (eq_sym E))).
Qed.
