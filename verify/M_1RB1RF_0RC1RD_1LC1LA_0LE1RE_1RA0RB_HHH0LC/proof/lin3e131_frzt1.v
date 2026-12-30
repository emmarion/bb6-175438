From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import e107_to_e472_return e111_conv_to_int e17_to_e54_endl e51_to_e107_sweep.
From L3 Require lin3b1_jump lin3e93_sweep lin3e105_skel.
Import ListNotations lin3b1_jump lin3e93_sweep lin3e105_skel lin3e111_marg lin3e123_tg.
Local Open Scope nat_scope.
Unset Lia Cache. Unset Nia Cache.

(* Five ways to meet a frozen word. Even K1 and V at 1
   use the same shorter train. *)
Inductive contactType := FromE | FromOdd | FromEven | FromV1 | FromV3.
Definition sourceK t := match t with FromE => KE | FromOdd | FromEven => K1 | _ => KV end.
Definition accepts t b : Prop :=
  match t with FromE => True | FromOdd => b=1 \/ b=3 | FromEven => b=0 \/ b=2
             | FromV1 => b=1 | FromV3 => b=3 end.
Definition nextK t := match t with FromOdd => K1 | _ => KE end.
Definition nextB t := match t with FromOdd => 0 | FromEven => 1 | FromV1 => 5 | _ => 4 end.
Definition nextQ t h q := match t with FromEven => S q | FromV1 | FromV3 => q+h-1 | _ => q+h end.
Definition nextH t h := match t with FromEven => h | _ => 1-h end.
Definition train_size t p := match t with FromEven | FromV1 => p-1 | _ => p end.

(* Except at even K1, reflect I in the upper edge zl. The sign
   determines the new digit without inspecting the output tape.
   At even K1 the value shifts and the head is unchanged. *)
Definition contactValue t (z I room:Z) :=
  (match t with FromE => 2*(z-I)-4 | FromOdd => 2*(z-I)-28 | FromEven => 4*I+5
              | FromV1 => (z-I+5)/2 | FromV3 => (z-I+13)/2 end - room)%Z.
Definition reaction t Hd q I (room:Z) : sst :=
  let z := zl (sourceK t,Hd,q,I) in
  let head := match t with
    | FromEven => Hd
    | _ => match Hd with [] => [if (0<=?z-I)%Z then 0 else 1] | _ => [] end
    end in
  (nextK t,head,nextQ t (length Hd) q,contactValue t z I room).

(* At width at least two the edge contributes a multiple of eight. *)
Definition contactResidue t b c room : Prop :=
  forall I, bokP b (bres I) ->
    accepts t (bres I) /\ forall w, bokP c (bres (contactValue t (8*w) I room)).
Local Opaque p4.
Lemma ordinary_residue t b p : (forall d, bokP b d -> accepts t d) ->
  contactResidue t b (nextB t) (Z.of_N (6*LpN p)).
Proof.
  intros C I E. specialize (C _ E). split; [exact C|]. intro w.
  pose proof (LpN_m4 p). destruct t; cbn [accepts contactValue nextB] in *;
    unfold bokP,bres,contactValue in *; lia.
Qed.
Lemma reaction_fit t Hd q I b c room : 2<=q -> contactResidue t b c room -> bokP b (bres I) -> length Hd<=1 ->
  fits (reaction t Hd q I room) (nextK t,nextH t (length Hd),nextQ t (length Hd) q,c).
Proof.
  intros Q C B H. pose proof (p4_pred q ltac:(lia)).
  assert (exists w,zl (sourceK t,Hd,q,I)=(8*w)%Z) as [w W]
    by (destruct Hd; cbn [zl]; [exists (p4 (q-1))|exists (2*p4 (q-1))%Z];lia).
  unfold reaction,fits. rewrite W. repeat (split; [first [reflexivity|destruct Hd,t;cbn [length nextH] in *;lia]|]).
  exact (proj2 (C I B) w).
Qed.
Definition contactMargin t (m room:Z) :=
  (match t with FromEven => 4*m-room-40 | FromV1 | FromV3 => m/2-room-16 | _ => 2*m-room-40 end)%Z.
Definition contactScale t := match t with FromEven => 8 | FromV1 | FromV3 => 1 | _ => 4 end%Z.
Lemma reaction_mg t Hd q I m room : 2<=q -> Mg (sourceK t,Hd,q,I) m -> (BQ q<=m)%Z -> (0<=room)%Z ->
  let a := reaction t Hd q I room in
  Mg a (contactMargin t m room) /\ (2*zl a=contactScale t * zl (sourceK t,Hd,q,I))%Z.
Proof.
  intros Q M B R. pose proof (BQ_ge q).
  pose proof (p4_pred q ltac:(lia)). pose proof (p4S' q).
  unfold reaction,contactValue. destruct Hd as [|h [|d Hd]]; cbn [Mg length zl] in *; [| |contradiction].
  - destruct (Z.leb_spec 0 (2*p4 q-I)); destruct t; cbn [Mg length nextQ contactValue contactScale contactMargin zl];
      rewrite ?Nat.add_0_r; lia.
  - destruct M as [Hh M]. destruct h as [|[|h]]; [| |lia]; destruct t;
      cbn [Mg length nextQ contactValue contactScale contactMargin zl]; rewrite ?Nat.add_1_r, ?Nat.sub_1_r, ?Nat.pred_succ; lia.
Qed.
