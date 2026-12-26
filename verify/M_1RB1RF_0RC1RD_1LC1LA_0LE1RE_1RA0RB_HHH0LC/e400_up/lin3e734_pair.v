From L3 Require lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e722_place lin3e723_intro lin3e723_train lin3e727_six lin3e731_render lin3e731_word lin3e734_frozen lin3e734_scale lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e723_train lin3e723_intro lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e731_render lin3e722_place lin3e727_six lin3e731_word lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e525_tick lin3e734_scale lin3e734_frozen lin3e93_sweep.
Local Open Scope nat_scope.
Lemma variable_A r P q s g :
 upRoom r P q -> priceA P g -> funding r false P q 3 s ->
 exists d,vobj s (OA (sixGap P::dtsN P) g)=Some d /\ beforeB (r+1) P (q+P+4) d.
Proof.
 intros Room ([G B] & M) H.
 pose proof (lift_price _ _ _ Room) as A.
 destruct Room as ([Pos _] & L & Q & U).
 assert (W:64<=q) by (unfold Pnx in Q;lia).
 destruct (whole_train r false P q s Pos L W U H) as (a & T & D).
 pose proof (small_cost P _ L U) as S0.
 pose proof (big_price P L) as Y.
 pose proof (lift_reserve r (p4 P) (p4 (Pnx P)) KE 1 (q+P+1) 2 a Pos
   ltac:(lia) ltac:(lia) A D) as E.
 destruct (bank_end (r+1) (p4 (Pnx P)) KE 1 (q+P+1) a g KV 1 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & F).
 rewrite M in F. exists d. unfold beforeB. replace (q+P+4) with (3+(q+P+1)) by lia.
 split;[cbn [vobj];rewrite T;exact O|exact F].
Qed.
Definition overSlots P q := q+P+4+PEof P.
Theorem count_slots r P q s g h :
 upRoom r P q -> ChSz P -> priceA P g -> priceB P h -> residueB P h=3 ->
 funding r false P q 3 s ->
 exists a, funding (r+1) true (Pnx P) (overSlots P q) 3 a /\
 forall xs,vsweepV s (addRow P [sixGap P] (Some g) (Some h) xs)=vsweepV a xs.
Proof.
 intros Room Word A B R H.
 destruct (variable_A _ _ _ _ _ Room A H) as (d & T & F).
 destruct Room as ([Pos _] & L & Q & U).
 assert (W:wideEnough P (q+P+4)) by (apply wider;lia).
 destruct (variable_B (r+1) P (q+P+4) d h ltac:(lia) Word W B F) as (a & E & I).
 rewrite R in I. exists a. split;[exact I|].
 pose proof (vobjZ_W _ _ _ (vobjX_Z _ _ _ E)) as J.
 intros xs. change (vsweepV s (VW (WM (sixGap P))::Aword P g::Bword P h::xs)=vsweepV a xs).
 assert (V:vitemV d (Bword P h)=Some a) by exact J.
 destruct P as [|P];[lia|].
 change (match vmk s (sixGap (S P)) with
   | Some u => match vobj u (OA (dtsN (S P)) g) with
       | Some v => vsweepV v (Bword (S P) h::xs) | None => None end
   | None => None end = vsweepV a xs).
 cbn [vobj vtrain] in T.
 destruct (vmk s (sixGap (S P))) as [u|] eqn:U0;[|discriminate].
 change (vobj u (OA (dtsN (S P)) g)=Some d) in T.
 rewrite T. cbn [vsweepV]. rewrite V. reflexivity.
Qed.
