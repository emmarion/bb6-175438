From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e521_scale lin3e35_kap lin3e20_zone lin3e476_step lin3e514_deficit lin3e573_guard lin3e564_request lin3e584_row lin3e584_plan lin3e371_end lin3e366_train lin3e233_train.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma altitude_mono k z t : z<=t -> altitude k z<=altitude k t.
Proof.
 intro H. induction H as [|t H IH];[lia|].
 change (altitude k z<=dvHeight (dP (profile k t)) (altitude k t)).
 unfold dvHeight,sizeD,z3,dbHeight,endHeight. lia.
Qed.
Lemma initial_spacing k :
 60<=k -> spacing (dP (profile k 0)) (altitude k 0) /\
 PEof (dP (profile k 0))+2=altitude k 0+3*P0K k+5.
Proof.
 intro K.
 destruct (spacing_step _ _ (start_spacing k)) as (_ & A & _).
 destruct (spacing_step _ _ (proj1 (third_spacing k K))) as (_ & B & C).
 change (spacing (Pnx (thirdSize k)) (nextHeight k) /\
    PEof (Pnx (thirdSize k))+2=nextHeight k+3*P0K k+5).
 split;[exact (C (third_spare k))|].
 change (PEof (thirdSize k)+jump_at k+1=riseHeight k+PEof (upstairs k)) in A.
 rewrite exponent_distance in A. unfold nextHeight. lia.
Qed.
Theorem depth_spacing k z :
 60<=k -> z<=k ->
 let P:=dP (profile k z) in let p:=altitude k z in
 spacing P p /\ p+6<=PEof P /\ PEof P+(z+2)=p+3*P0K k+5.
Proof.
 intros K H. pose proof (proj2 (proj2 (profile_width k z K H))) as L.
 induction z as [|z IH].
 - destruct (initial_spacing k K) as [T E]. split;[exact T|lia].
 - destruct (IH ltac:(lia)) as (T & A & E).
   destruct (spacing_step _ _ T) as (_ & B & C).
   rewrite (proj1 (profile_next k z)). split;[exact (C A)|].
   change (altitude k (S z)) with (dvHeight (dP (profile k z)) (altitude k z)). lia.
Qed.
