From L3 Require Import e126_to_e402_gate e131_to_f44_vnil e51_to_e111_item.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e82_word lin3e51_wakef lin3e93_sweep.
Import lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e133_foldv lin3e82_word lin3e51_wakef lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Definition canStart (s:sst) := let '(_,hd,q,x):=s in (-4<=lval hd q x)%Z.
Ltac lower_cases H :=
 repeat (match type of H with
 | (if ?c then _ else _)=_ => destruct c eqn:?
 | (match ?c with _ => _ end)=_ => destruct c eqn:? end;try discriminate H);
 bools; unfold canStart,lval in *;cbn [hv] in *;lia.
Lemma floor_E s p g t : vfrz s p g=Some t -> canStart s.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrz. cbv zeta. intro H.
 destruct k;destruct hd as [|x [|y hd]];try discriminate H;lower_cases H.
Qed.
Lemma floor_X s p g t : vfrzX s p g=Some t -> canStart s.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzX. cbv zeta. intro H.
 destruct k;[exact (floor_E _ _ _ _ H)| |];destruct hd as [|x [|y hd]];lower_cases H.
Qed.
Lemma floor_Z s p g t : vfrzZ s p g=Some t -> canStart s.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzZ. destruct k;try apply floor_X.
 destruct (bres I =? 2);[|apply floor_X].
 destruct (bchkG p g);[|discriminate]. unfold frz2F. intro H.
 destruct hd as [|x [|y hd]];lower_cases H.
Qed.
Lemma floor_1 hd q I p t :
 let s:=(K1,hd,q,I) in frz1F hd q I p=Some t -> canStart s.
Proof.
 unfold frz1F. cbv zeta. intro H. destruct hd as [|x [|y hd]];lower_cases H.
Qed.
Lemma floor_3 hd q I p t :
 let s:=(KV,hd,q,I) in frzv3F hd q I p=Some t -> canStart s.
Proof.
 unfold frzv3F. cbv zeta. intro H. destruct hd as [|x [|y hd]];lower_cases H.
Qed.
Lemma floor_W s p g t : vfrzW s p g=Some t -> canStart s.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzW. destruct k;[apply floor_Z| |].
 - destruct (bres I =? 1);[|apply floor_Z]. destruct (bchk p g);[apply floor_1|discriminate].
 - destruct ((bres I =? 2)||(bres I =? 3))%bool;[|apply floor_Z].
   destruct (bchk p g);[apply floor_3|discriminate].
Qed.
Lemma floor_V s p t : vfrzV p s=Some t -> canStart s.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzV. destruct k;[discriminate| |].
 - destruct (bres I =? 1);[apply floor_1|discriminate].
 - destruct ((bres I =? 2)||(bres I =? 3))%bool;[apply floor_3|discriminate].
Qed.
